/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Edges
public import HighDimPolya.Pairing.Shifts
import Mathlib.Tactic

/-! # Charge estimates and partition bounds -/

/-! ## Paired Independent Shift Split -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

def pairedFrozenCoordinates {d A : ℕ} (model : Fin A ↪ Fin d)
    (x : {k // k∉range model} → ℝ) : Ambient d :=
  WithLp.toLp 2 (fun k => if hk : k∉range model then x ⟨k,hk⟩ else 0)

theorem pairedFrozenCoordinates_measurable {d A : ℕ} (model : Fin A ↪ Fin d) :
    Measurable (pairedFrozenCoordinates model) := by
  apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro k
  by_cases hk : k∉range model
  · simpa only [dite_eq_left hk] using
      (measurable_pi_apply (⟨k,hk⟩ : {k // k∉range model}) :
        Measurable (fun x : {k // k∉range model} → ℝ => x ⟨k,hk⟩))
  · simpa only [dite_eq_right hk] using
      (measurable_const : Measurable (fun _ : {k // k∉range model} → ℝ => (0:ℝ)))

def pairedFrozenCoordinateLaw {d A : ℕ} (model : Fin A ↪ Fin d) (width : Fin d → ℝ) :
    Measure (Ambient d) :=
  (Measure.pi (fun i : {k // k∉range model} => pairedCoordinateLaw (width i.1))).map
    (pairedFrozenCoordinates model)

theorem pairedFrozenCoordinateLaw_isProbability {d A : ℕ} (model : Fin A ↪ Fin d)
    (width : Fin d → ℝ) (hw : ∀ k,0<width k) :
    IsProbabilityMeasure (pairedFrozenCoordinateLaw model width) := by
  have : ∀ i : {k // k∉range model}, IsProbabilityMeasure (pairedCoordinateLaw (width i.1)) :=
    fun i => pairedCoordinateLaw_isProbability (hw i.1)
  unfold pairedFrozenCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff (pairedFrozenCoordinates_measurable model).aemeasurable).2
    inferInstance

private theorem measurableSet_admissibleFrozenShift {d : ℕ} (active : Set (Fin d))
    (width : Fin d → ℝ) : MeasurableSet {r | AdmissibleFrozenShift active width r} := by
  have he : {r | AdmissibleFrozenShift active width r} =
    (⋂ k : ↥active,{r : Ambient d | r k.1=0}) ∩ (⋂ k : ↥(activeᶜ),{r : Ambient d | |r k.1|<width k.1}) := by
    ext r
    simp only [mem_ofPred_eq,AdmissibleFrozenShift,mem_inter_iff,mem_iInter,Subtype.forall,mem_compl_iff]
  rw [he]
  exact (MeasurableSet.iInter fun k : ↥active =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k.1).measurable (measurableSet_singleton 0)).inter
    (MeasurableSet.iInter fun k : ↥(activeᶜ) =>
      measurableSet_lt ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k.1).abs.measurable) measurable_const)

theorem ae_pairedFrozenCoordinateLaw_admissible {d A : ℕ} (model : Fin A ↪ Fin d)
    (width : Fin d → ℝ) (hw : ∀ k,0<width k) :
    ∀ᵐ r ∂pairedFrozenCoordinateLaw model width, AdmissibleFrozenShift (range model) width r := by
  let I := {k // k∉range model}
  let μ := fun i : I => pairedCoordinateLaw (width i.1)
  have : ∀ i : I, IsProbabilityMeasure (μ i) := fun i => pairedCoordinateLaw_isProbability (hw i.1)
  unfold pairedFrozenCoordinateLaw
  apply (ae_map_iff (pairedFrozenCoordinates_measurable model).aemeasurable
    (measurableSet_admissibleFrozenShift (range model) width)).2
  have h : ∀ᵐ x : I → ℝ ∂Measure.pi μ, ∀ i, |x i|<width i.1 := Filter.eventually_all.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (ae_pairedCoordinateLaw_abs_lt (hw i.1))
  filter_upwards [h] with x hx
  constructor
  · intro k hk
    simp only [pairedFrozenCoordinates,PiLp.toLp_apply,dite_eq_right (not_not_intro hk)]
  · intro k hk
    simpa only [pairedFrozenCoordinates,PiLp.toLp_apply,dite_eq_left hk] using hx ⟨k,hk⟩

theorem pairedShiftProbabilityLaw_eq_independent {d A : ℕ} (model : Fin A ↪ Fin d)
    (width : Fin d → ℝ) (hw : ∀ k,0<width k) :
    pairedShiftProbabilityLaw (pairedCoordinateProductDensity (width ∘ model))
      (selectedDirectionIsometry model) (pairedFrozenCoordinateLaw model width) =
        pairedCoordinateIndependentLaw width := by
  let R := range model
  let I := {k // k∉R}
  let : Fintype (↥R) := Subtype.fintype _
  let μ := fun k => pairedCoordinateLaw (width k)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k => pairedCoordinateLaw_isProbability (hw k)
  let μA := Measure.pi (fun a : Fin A => μ (model a))
  let μI := Measure.pi (fun k : I => μ k.1)
  let coord : Fin A ≃ ↥R := Equiv.ofInjective model model.injective
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : R => ℝ) coord
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun k => k∈R)
  let merge := split.symm ∘ Prod.map reindex (id : (I → ℝ) → (I → ℝ))
  have hp : MeasurePreserving merge (μA.prod μI) (Measure.pi μ) :=
    ((measurePreserving_piEquivPiSubtypeProd μ (fun k => k∈R)).symm split).comp
      ((measurePreserving_piCongrLeft (fun k : R => μ k.1) coord).prod (MeasurePreserving.id μI))
  let activeMap := MeasurableEquiv.toLp 2 (Fin A → ℝ)
  let fullMap := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let frozenMap := pairedFrozenCoordinates model
  let shift := fun p : Ambient A × Ambient d => p.2+selectedDirectionIsometry model p.1
  have hfrozen : Measurable frozenMap := pairedFrozenCoordinates_measurable model
  have hshift : Measurable shift := measurable_snd.add
    ((selectedDirectionIsometry model).continuous.measurable.comp measurable_fst)
  have he : shift ∘ Prod.map activeMap frozenMap = fullMap ∘ merge := by
    funext p
    apply PiLp.ext
    intro k
    have hsplit : split (merge p)=(reindex p.1,p.2) := split.apply_symm_apply _
    change (frozenMap p.2+selectedDirectionIsometry model (activeMap p.1)) k = merge p k
    rw [PiLp.add_apply,selectedDirectionIsometry_apply]
    by_cases hk : k∈R
    · obtain ⟨a,rfl⟩ := hk
      rw [selectedDirection_apply_selected model model.injective]
      have hcoord := congrFun (congrArg Prod.fst hsplit) (coord a)
      change merge p (model a)=reindex p.1 (coord a) at hcoord
      rw [hcoord,show reindex p.1 (coord a)=p.1 a from
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) coord p.1 a]
      simp only [frozenMap,pairedFrozenCoordinates,PiLp.toLp_apply,dite_eq_right (not_not_intro (mem_range_self a)),
        zero_add]; rfl
    · change k∉range model at hk
      rw [selectedDirection_apply_notMem model _ hk,add_zero]
      have hcoord := congrFun (congrArg Prod.snd hsplit) (⟨k,hk⟩ : I)
      change merge p k=p.2 ⟨k,hk⟩ at hcoord
      rw [hcoord]
      simp only [frozenMap,pairedFrozenCoordinates,PiLp.toLp_apply,dite_eq_left hk]
  unfold pairedShiftProbabilityLaw
  rw [← pairedCoordinateIndependentLaw_eq_density (width ∘ model) (fun a => hw (model a))]
  change Measure.map shift ((Measure.map activeMap μA).prod (Measure.map frozenMap μI)) =
    Measure.map fullMap (Measure.pi μ)
  rw [Measure.map_prod_map μA μI activeMap.measurable hfrozen,
    Measure.map_map hshift (activeMap.measurable.prodMap hfrozen),he,
    ← Measure.map_map fullMap.measurable hp.measurable,hp.map_eq]

theorem pairedCoordinateIndependentLaw_isProbability {d : ℕ}
    (width : Fin d → ℝ) (hw : ∀ k,0<width k) :
    IsProbabilityMeasure (pairedCoordinateIndependentLaw width) := by
  let μ := fun k => pairedCoordinateLaw (width k)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k => pairedCoordinateLaw_isProbability (hw k)
  unfold pairedCoordinateIndependentLaw
  exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (Measure.pi μ))

theorem ae_pairedCoordinateIndependentLaw_strict_box {d : ℕ}
    (width : Fin d → ℝ) (hw : ∀ k,0<width k) :
    ∀ᵐ r ∂pairedCoordinateIndependentLaw width,r∈strictFrequencyShiftBox width := by
  rw [pairedCoordinateIndependentLaw_eq_density width hw]
  apply (ae_withDensity_iff (pairedCoordinateProductDensity_contDiff width).continuous.measurable.ennreal_ofReal).2
  filter_upwards with r h
  have hne : pairedCoordinateProductDensity width r≠0 := fun hz => h (by rw [hz,ENNReal.ofReal_zero])
  intro k
  exact (pairedCoordinateProductDensity_tsupport width hw (subset_tsupport _ hne) k).trans_lt
    (by linarith only [hw k])

end HighDimPolya

end
end

/-! ## Primary Paired Manuscript Widths -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

def primaryPairedOrderedYAxes {d K : ℕ} (coords : List (Fin d)) (e : Fin K → Fin d) :
    List (Fin d) :=
  coords.filter (fun k => decide (k∉range e))

def primaryPairedManuscriptWidths {d K : ℕ} (coords : List (Fin d)) (e : Fin K → Fin d)
    (az : ℝ) (k : Fin d) : ℝ :=
  if k∈range e then az else sourceYShiftWidth ((primaryPairedOrderedYAxes coords e).idxOf k)

theorem sourceYShiftWidth_pos (i : ℕ) : 0<sourceYShiftWidth i := by
  unfold sourceYShiftWidth
  positivity

theorem sourceYShiftWidth_le_default (i : ℕ) : sourceYShiftWidth i≤1/1000 := by
  have hi : (1:ℝ)≤((i:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
  unfold sourceYShiftWidth
  exact div_le_self (by norm_num) hi

theorem sourceYShiftWidth_antitone : Antitone sourceYShiftWidth := by
  intro j k h
  have hjk : (j:ℝ)≤k := by exact_mod_cast h
  unfold sourceYShiftWidth
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add hjk (le_refl (2:ℝ))) 2)

theorem primaryPairedManuscriptWidths_pos {d K : ℕ} (coords : List (Fin d)) (e : Fin K → Fin d)
    {az : ℝ} (haz : 0<az) (k : Fin d) :
    0<primaryPairedManuscriptWidths coords e az k := by
  unfold primaryPairedManuscriptWidths
  split
  · exact haz
  · exact sourceYShiftWidth_pos _

theorem primaryPairedManuscriptWidths_bound {d K : ℕ} (coords : List (Fin d)) (e : Fin K → Fin d)
    {az S : ℝ} (hS : (1:ℝ)/1000≤S) (haz : az≤S) (k : Fin d) :
    primaryPairedManuscriptWidths coords e az k≤S := by
  unfold primaryPairedManuscriptWidths
  split
  · exact haz
  · exact (sourceYShiftWidth_le_default _).trans hS

theorem primaryPairedManuscriptWidths_retained {d K : ℕ} (coords : List (Fin d))
    (e : Fin K → Fin d) (az : ℝ) (k : Fin K) :
    primaryPairedManuscriptWidths coords e az (e k)=az := by
  simp only [primaryPairedManuscriptWidths,ite_eq_left (mem_range_self k)]

def primaryPairedEarlyAxis {d J : ℕ} (coords : List (Fin d)) (hlen : J+1≤coords.length)
    (j : Fin (J+1)) : Fin d :=
  coords.get (Fin.castLE hlen j)

theorem primaryPairedEarlyAxis_mem {d J : ℕ} (coords : List (Fin d)) (hlen : J+1≤coords.length)
    (j : Fin (J+1)) : primaryPairedEarlyAxis coords hlen j∈coords.take (J+1) := by
  have hj : (j:ℕ)<(coords.take (J+1)).length := by
    rw [List.length_take,min_eq_left hlen]
    exact j.isLt
  have hh : (coords.take (J+1)).get ⟨j,hj⟩=primaryPairedEarlyAxis coords hlen j := by
    simp only [List.get_eq_getElem,List.getElem_take,primaryPairedEarlyAxis,Fin.val_castLE]
  rw [← hh]
  exact List.get_mem _ _

private theorem primaryPairedEarlyAxis_range {d J : ℕ} (coords : List (Fin d)) (hlen : J+1≤coords.length) :
    range (primaryPairedEarlyAxis coords hlen) = {k | k∈coords.take (J+1)} := by
  ext k
  constructor
  · rintro ⟨j,rfl⟩
    exact primaryPairedEarlyAxis_mem coords hlen j
  · intro hk
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hk
    have hlen' : (coords.take (J+1)).length=J+1 := by rw [List.length_take,min_eq_left hlen]
    refine ⟨Fin.cast hlen' j,?_⟩
    rw [← hj]
    simp only [primaryPairedEarlyAxis,List.get_eq_getElem,Fin.val_castLE,Fin.val_cast,List.getElem_take]

def primaryPairedOrderedModel {d J K : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hlen : J+1≤coords.length)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hY : ∀ k∈coords.take (J+1), ∀ j,e j≠k) : Fin ((J+1)+K) ↪ Fin d :=
  finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim (primaryPairedEarlyAxis coords hlen) e, by
    intro lhs rhs h
    rcases lhs with j | j <;> rcases rhs with k | k
    · have hh : Fin.castLE hlen j=Fin.castLE hlen k := hnd.get_inj_iff.mp h
      exact congrArg Sum.inl (Fin.ext (congrArg (fun a : Fin coords.length => a.val) hh))
    · exact (hY _ (primaryPairedEarlyAxis_mem coords hlen j) k h.symm).elim
    · exact (hY _ (primaryPairedEarlyAxis_mem coords hlen k) j h).elim
    · exact congrArg Sum.inr (he h)⟩

theorem primaryPairedOrderedModel_range {d J K : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hlen : J+1≤coords.length)
    (e : Fin K → Fin d) (he : Function.Injective e) (hY : ∀ k∈coords.take (J+1), ∀ j,e j≠k) :
    range (primaryPairedOrderedModel coords hnd hlen e he hY) =
      {k | k∈coords.take (J+1)} ∪ range e := by
  change range (Sum.elim (primaryPairedEarlyAxis coords hlen) e ∘ finSumFinEquiv.symm)=_
  rw [range_comp,Equiv.range_eq_univ,image_univ,Set.Sum.elim_range,primaryPairedEarlyAxis_range]

theorem primaryPairedManuscriptWidths_early {d J K : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hlen : J+1≤coords.length)
    (e : Fin K → Fin d) (hY : ∀ k∈coords.take (J+1), ∀ j,e j≠k) (az : ℝ) (j : Fin (J+1)) :
    primaryPairedManuscriptWidths coords e az (primaryPairedEarlyAxis coords hlen j)=sourceYShiftWidth j.val := by
  let k := primaryPairedEarlyAxis coords hlen j
  have hk := primaryPairedEarlyAxis_mem coords hlen j
  have hn : k∉range e := fun ⟨i,hi⟩ => hY _ hk i hi
  let p := fun i : Fin d => decide (i∉range e)
  have hp : (coords.take (J+1)).filter p = coords.take (J+1) :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (fun ⟨i,hi⟩ => hY x hx i hi)
  have hprefix : coords.take (J+1) <+: primaryPairedOrderedYAxes coords e := by
    refine ⟨(coords.drop (J+1)).filter p,?_⟩
    change coords.take (J+1) ++ (coords.drop (J+1)).filter p = coords.filter p
    conv_rhs => rw [← List.take_append_drop (J+1) coords,List.filter_append,hp]
  have heq : (primaryPairedOrderedYAxes coords e).idxOf k=coords.idxOf k :=
    (hprefix.idxOf_eq_of_mem hk).symm.trans ((List.take_prefix (J+1) coords).idxOf_eq_of_mem hk)
  rw [primaryPairedManuscriptWidths,ite_eq_right hn,heq]
  exact congrArg sourceYShiftWidth (List.get_idxOf hnd (Fin.castLE hlen j))

theorem primaryPairedOrderedModel_comp_widths {d J K : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hlen : J+1≤coords.length)
    (e : Fin K → Fin d) (he : Function.Injective e) (hY : ∀ k∈coords.take (J+1), ∀ j,e j≠k)
    (az : ℝ) :
    primaryPairedManuscriptWidths coords e az ∘ primaryPairedOrderedModel coords hnd hlen e he hY =
      sourceShiftWidths (J+1) K az := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Function.comp_apply,primaryPairedOrderedModel,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,finSumFinEquiv_symm_apply_castAdd,Function.Embedding.coeFn_mk,Sum.elim_inl,
      sourceShiftWidths,Fin.addCases_left]
      using primaryPairedManuscriptWidths_early coords hnd hlen e hY az j
  · simpa only [Function.comp_apply,primaryPairedOrderedModel,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,finSumFinEquiv_symm_apply_natAdd,Function.Embedding.coeFn_mk,Sum.elim_inr,
      sourceShiftWidths,Fin.addCases_right]
      using primaryPairedManuscriptWidths_retained coords e az j

theorem sum_primaryPairedManuscriptWidths_le {d K : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hD : coords.length=d)
    (e : Fin K → Fin d) (he : Function.Injective e) (hK : 0<K)
    {az : ℝ} (haz : az≤1/(K:ℝ)) :
    (∑ k,primaryPairedManuscriptWidths coords e az k)≤1001/1000 := by
  let f := primaryPairedManuscriptWidths coords e az
  let enumerate := fun j : Fin d => coords.get (Fin.cast hD.symm j)
  have hinj : Function.Injective enumerate := fun _ _ h => (finCongr hD.symm).injective (hnd.get_inj_iff.mp h)
  have hfull (k : Fin d) : k∈coords := by
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hinj k
    exact List.get_mem _ _
  let ys := primaryPairedOrderedYAxes coords e
  have hyN : ys.Nodup := hnd.sublist List.filter_sublist
  have hyMem (k : Fin d) : k∈ys ↔ k∉range e := by
    simp only [ys,primaryPairedOrderedYAxes,List.mem_filter,decide_eq_true_eq,hfull,true_and]
  let yIndex := (List.Nodup.getEquiv ys hyN).trans (Equiv.subtypeEquivRight hyMem)
  let zIndex := Equiv.ofInjective e he
  let : Fintype (↥(range e)) := Subtype.fintype _
  have hzsum : (∑ k : ↥(range e), f k.1)=(K:ℝ)*az := by
    rw [← zIndex.sum_comp (fun k : ↥(range e) => f k.1)]
    have hh (k : Fin K) : f (zIndex k).1=az := primaryPairedManuscriptWidths_retained coords e az k
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hysum : (∑ k : {k : Fin d // k∉range e}, f k.1)=∑ j : Fin ys.length,sourceYShiftWidth j.val := by
    rw [← yIndex.sum_comp (fun k : {k : Fin d // k∉range e} => f k.1)]
    apply Finset.sum_congr rfl
    intro j _
    have hn : (yIndex j).1∉range e := (yIndex j).2
    change primaryPairedManuscriptWidths coords e az (yIndex j).1=_
    rw [primaryPairedManuscriptWidths,ite_eq_right hn]
    exact congrArg sourceYShiftWidth (List.get_idxOf hyN j)
  have hy : (∑ j : Fin ys.length, sourceYShiftWidth j.val)≤1/1000 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_sourceYShiftWidth_le _
  have hq : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hz : (K:ℝ)*az≤1 := calc
    _ ≤ (K:ℝ)*(1/(K:ℝ)) := mul_le_mul_of_nonneg_left haz hq.le
    _ = _ := by field_simp
  change (∑ k,f k)≤_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k∈range e) f,hzsum,hysum]
  linarith only [hy,hz]

end HighDimPolya

end
end

/-! ## Primary Joint Charge -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false

theorem primaryGlobalLeaf_band_le {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (leaf : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (p : PrimaryGlobalLabel) (hp : primaryGlobalLeafCode coords count ρ hρ 0 leaf = some p) :
    p.2.1 ≤ count := by
  let f : Option PrimaryGlobalLabel → ℕ := fun q => if q = some p then 1 else 0
  by_contra! hn
  have hz : (∑ i,f (primaryGlobalLeafCode coords count ρ hρ 0 i)) = 0 := by
    rw [primaryGlobalLeafCode_sum, show f none = 0 by simp [f], zero_add]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun n h => ?_
    have hne : n ≠ p.2.1 := by have := Finset.mem_range.mp h; omega
    have he (a b : Bool) : f (some ((0+j,a),(n,b))) = 0 := by
      apply ite_eq_right
      intro h
      exact hne (congrArg (fun q : PrimaryGlobalLabel => q.2.1) (Option.some.inj h))
    simp only [he, add_zero]
  have hl := Finset.single_le_sum (f := fun i => f (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ leaf)
  simp [hz,hp,f] at hl

def primaryJointChargeFactor (d K count : ℕ) (p : Option PrimaryGlobalLabel) : ℝ :=
  (if primaryOutputLabelExtreme d K count p then 1+(d:ℝ) else 1) *
    (primaryGlobalLengthCost d 1 p)^8

theorem primaryJointChargeFactor_basic (d K count : ℕ) (p : Option PrimaryGlobalLabel) :
    1 ≤ primaryJointChargeFactor d K count p := by
  apply one_le_mul_of_one_le_of_one_le
  · split <;> simp
  · exact one_le_pow₀ (primaryGlobalLengthCost_one_le d p)

theorem primaryJointChargeFactor_pair (d K count : ℕ) (p q : Option PrimaryGlobalLabel) :
    primaryJointChargeFactor d K count p ≤
      (if primaryOutputLabelExtreme d K count p ∨ primaryOutputLabelExtreme d K count q
        then (1+(d:ℝ))^1 else 1) *
      (primaryGlobalLengthCost d 1 p + primaryGlobalLengthCost d 1 q)^8 := by
  unfold primaryJointChargeFactor
  apply mul_le_mul
  · by_cases h : primaryOutputLabelExtreme d K count p
    · simp [h]
    · simp only [h, ite_false, false_or, pow_one]; split <;> simp
  · exact pow_le_pow_left₀ (primaryGlobalLengthCost_nonneg _ _ _)
      (le_add_of_nonneg_right (primaryGlobalLengthCost_nonneg _ _ _)) _
  · positivity
  · split <;> positivity

end HighDimPolya

end
end

/-! ## Primary Charge Estimates -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal

theorem primaryJointChargeFactor_y (d K count : ℕ) (p : PrimaryGlobalLabel) :
    (1+(p.1.1:ℝ)+p.2.1)^8 ≤ primaryJointChargeFactor d K count (some p) := by
  unfold primaryJointChargeFactor
  simp only [primaryGlobalLengthCost,pow_one]
  apply le_mul_of_one_le_left (by positivity)
  split <;> simp

theorem primaryJointChargeFactor_z (d K count : ℕ) (p : PrimaryGlobalLabel) (hp : d-K≤p.1.1)
    {az : ℝ} (_ha : 0<az) (hd : az⁻¹ ≤ (d:ℝ)) :
    (1+(p.2.1:ℝ))^6/az ≤ primaryJointChargeFactor d K count (some p) := by
  have he : primaryOutputLabelExtreme d K count (some p) := Or.inl hp
  unfold primaryJointChargeFactor
  rw [ite_eq_left he,div_eq_mul_inv,mul_comm]
  simp only [primaryGlobalLengthCost,pow_one]
  apply mul_le_mul (hd.trans (by linarith)) _ (by positivity) (by positivity)
  exact (pow_le_pow_right₀ (by simp : 1 ≤ 1+(p.2.1:ℝ)) (by decide : 6≤8)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) p.1.1]) _)

theorem primaryJointChargeFactor_center (d K count : ℕ) :
    (d:ℝ) ≤ primaryJointChargeFactor d K count none := by
  unfold primaryJointChargeFactor
  rw [ite_eq_left (show primaryOutputLabelExtreme d K count none from trivial)]
  exact (show (d:ℝ) ≤ 1+d by linarith).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (primaryGlobalLengthCost_one_le d none)))

theorem primaryJointCharge_le {a b C D T l : ℝ} (ha : 0≤a) (hab : a≤b) (hC : 0≤C)
    (hCD : C≤D) (hT : 0≤T) (hl : 0<l) :
    C*a*T/l ≤ D/l*b*T := by
  rw [show D/l*b*T = D*b*T/l by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hCD hab ha (hC.trans hCD)) hT) hl.le

end HighDimPolya

end
end

/-! ## Supported Partition Budgets -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped Classical ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {label : Type*} [Fintype label] {spaces : label → Type*}
  [∀ i, NormedAddCommGroup (spaces i)] [∀ i, InnerProductSpace ℂ (spaces i)]
  [∀ i, CompleteSpace (spaces i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : ∀ i, spaces i →ₗᵢ[ℂ] H) (D : label → label → H →L[ℂ] H)

omit [∀ (i : label), CompleteSpace (spaces i)] in
theorem supportedFromEntries_apply (entry : ∀ row col, spaces col →L[ℂ] spaces row)
    (point : PiLp 2 spaces) (row : label) :
    (pairedBlockFromEntries entry point) row = ∑ col, entry row col (point col) := by
  change (∑ col, (entry row col).comp (PiLp.proj 2 spaces col)) point = _
  exact sum_apply _ _ _

omit [∀ (i : label), CompleteSpace (spaces i)] in
@[simp] theorem supportedFromEntries_entry (entry : ∀ row col, spaces col →L[ℂ] spaces row)
    (row col : label) :
    pairedFiniteBlockEntry (pairedBlockFromEntries entry) row col = entry row col := by
  apply ContinuousLinearMap.ext
  intro point
  change (pairedBlockFromEntries entry (PiLp.single 2 col point)) row = _
  rw [supportedFromEntries_apply, Fintype.sum_eq_single col]
  · rw [PiLp.single_eq_same]
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne, map_zero]

def supportedPartitionBlock : PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  pairedBlockFromEntries fun i j => (adjoint (V i).toContinuousLinearMap).comp
    ((D i j).comp (V j).toContinuousLinearMap)

theorem supportedPartitionBlock_selfAdjoint (h : ∀ i j,adjoint (D i j)=D j i) :
    IsSelfAdjoint (supportedPartitionBlock V D) := by
  apply isSelfAdjoint_iff'.2
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  unfold supportedPartitionBlock
  simp only [supportedFromEntries_apply,sum_inner,inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← adjoint_inner_right,adjoint_comp,adjoint_comp,adjoint_adjoint,h,comp_assoc]

theorem supportedPartitionBlock_trace_le (i j : label) :
    extendedTraceNorm (pairedFiniteBlockEntry (supportedPartitionBlock V D) i j) ≤ extendedTraceNorm (D i j) := by
  unfold supportedPartitionBlock
  rw [supportedFromEntries_entry]
  exact extendedTraceNorm_cross_isometry_le _ _ _

theorem supportedPartitionBlock_square_le {ι κ : Type*} (i j : label)
    (localBasis : HilbertBasis ι ℂ (spaces j)) (basis : HilbertBasis κ ℂ H) :
    hilbertSchmidtEnergy (pairedFiniteBlockEntry (supportedPartitionBlock V D) i j) localBasis ≤
      hilbertSchmidtEnergy (D i j) basis := by
  unfold supportedPartitionBlock
  rw [supportedFromEntries_entry]
  exact hilbertSchmidtEnergy_cross_isometry_le _ _ _ _ _

theorem sum_pairedEdgeNeighbor_eq (good : label → label → Prop) (i : label) (f : label → ℝ) :
    (∑ j : PairedEdgeNeighbor good i, f j.val) = ∑ j, if good i j then f j else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (good i) (fun j => if good i j then f j else 0)]
  have hz : (∑ j : {j // ¬ good i j}, if good i j.val then f j.val else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right j.property
  rw [hz,add_zero]
  exact Finset.sum_congr rfl fun j _ => (ite_eq_left j.property).symm

theorem supportedPartitionBlock_good_trace (good : label → label → Prop)
    (htrace : ∀ i j,IsTraceClass (D i j)) :
    pairedCompactEdgeTraceBudget (supportedPartitionBlock V D) good ≤
      ∑ i, ∑ j, if good i j then (extendedTraceNorm (D i j)).toReal else 0 := by
  apply Finset.sum_le_sum
  intro i _
  rw [← sum_pairedEdgeNeighbor_eq good i (fun j => (extendedTraceNorm (D i j)).toReal)]
  exact Finset.sum_le_sum fun j _ =>
    ENNReal.toReal_mono (ne_of_lt (htrace i j.val)) (supportedPartitionBlock_trace_le V D i j.val)

theorem supportedPartitionBlock_good_square {indices : label → Type*} {κ : Type*}
    (localBasis : ∀ i,HilbertBasis (indices i) ℂ (spaces i)) (basis : HilbertBasis κ ℂ H)
    (good : label → label → Prop) (htrace : ∀ i j,IsTraceClass (D i j)) :
    pairedCompactEdgeSquareBudget localBasis (supportedPartitionBlock V D) good ≤
      (∑ i, ∑ j, if good i j then hilbertSchmidtEnergy (D i j) basis else 0).toReal := by
  have hf (i j : label) : hilbertSchmidtEnergy (D i j) basis ≠ ⊤ :=
    ne_of_lt ((hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite _ _ (htrace i j)).trans_lt ENNReal.ofReal_lt_top)
  have hterm (i j : label) : (if good i j then hilbertSchmidtEnergy (D i j) basis else 0) ≠ ⊤ := by
    split
    · exact hf i j
    · exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr (fun j _ => hterm i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.toReal_sum (fun j _ => hterm i j)]
  simp only [apply_ite ENNReal.toReal,ENNReal.toReal_zero]
  rw [← sum_pairedEdgeNeighbor_eq good i (fun j => (hilbertSchmidtEnergy (D i j) basis).toReal)]
  exact Finset.sum_le_sum fun j _ => ENNReal.toReal_mono (hf i j.val)
    (supportedPartitionBlock_square_le V D i j.val (localBasis j.val) basis)

end HighDimPolya

end
end

/-! ## Partition Row Gram -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped Classical ENNReal ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

section
variable {d n : ℕ} {ι : Type} [Fintype ι] (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
local notation "N" => (Fintype.card (ι × Fin n))
local notation "Freq" => (Lp ℂ 2 (angularFrequencyMeasure d))
local notation "X" => (PiLp 2 (fun _ : ι => VectorDomainL2 Ω n))
local notation "idx" => (Fintype.equivFin (ι × Fin n))

def partitionRowFactor (A : FourierUnitRowData d N) : X →L[ℂ] Freq :=
  ∑ i : ι,∑ k : Fin n, (weightedDomainFourier Ω (star (A.component (idx (i,k))))).comp
    ((PiLp.proj 2 (fun _ : Fin n => ComplexDomainL2 Ω) k).comp
      (PiLp.proj 2 (fun _ : ι => VectorDomainL2 Ω n) i))

theorem partitionRowFactor_apply (A : FourierUnitRowData d N) (v : X) :
    partitionRowFactor (ι := ι) (n := n) Ω A v =
      ∑ i : ι,∑ k : Fin n, weightedDomainFourier Ω (star (A.component (idx (i,k)))) (v i k) := by
  simp only [partitionRowFactor,sum_apply,comp_apply,PiLp.proj_apply]

theorem partitionRowFactor_adjoint (A : FourierUnitRowData d N) (v : Freq) (i : ι) (k : Fin n) :
    adjoint (partitionRowFactor (ι := ι) (n := n) Ω A) v i k =
      adjoint (weightedDomainFourier Ω (star (A.component (idx (i,k))))) v := by
  let w : X := WithLp.toLp 2 fun j => WithLp.toLp 2 fun m =>
    adjoint (weightedDomainFourier Ω (star (A.component (idx (j,m))))) v
  have he : adjoint (partitionRowFactor (ι := ι) (n := n) Ω A) v=w := by
    apply ext_inner_left ℂ
    intro u
    rw [adjoint_inner_right,partitionRowFactor_apply]
    simp only [sum_inner,PiLp.inner_apply,w,adjoint_inner_right]
  rw [he]

theorem partitionRowFactor_product (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) :
    (partitionRowFactor (ι := ι) (n := n) Ω A).comp (adjoint (partitionRowFactor (ι := ι) (n := n) Ω B)) =
      (domainPositionData hΩ hf).unitRowProduct A B := by
  apply ContinuousLinearMap.ext
  intro u
  rw [comp_apply,partitionRowFactor_apply]
  unfold SignedPositionData.unitRowProduct SignedPositionData.rowProduct
  rw [← (idx).sum_comp (fun k => (domainPositionData hΩ hf).fourierProduct (A.component k) (B.component k)),
    Fintype.sum_prod_type]
  simp only [sum_apply,partitionRowFactor_adjoint,domain_fourierProduct_factor,comp_apply]

theorem partitionRowFactor_coeFn (A : FourierUnitRowData d N) (v : X) :
    (partitionRowFactor (ι := ι) (n := n) Ω A v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ i : ι,∑ k : Fin n, conj ((A.weight ξ:ℂ)*A.row ξ (idx (i,k)))*
        ⟪planeWaveVector Ω ξ,v i k⟫_ℂ := by
  let f := fun (i : ι) (k : Fin n) => weightedDomainFourier Ω (star (A.component (idx (i,k)))) (v i k)
  have h (i : ι) (k : Fin n) : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      f i k ξ = conj ((A.weight ξ:ℂ)*A.row ξ (idx (i,k)))*⟪planeWaveVector Ω ξ,v i k⟫_ℂ := by
    filter_upwards [weightedDomainFourier_coeFn Ω (star (A.component (idx (i,k)))) (v i k),
      Lp.coeFn_star (A.component (idx (i,k))),A.component_coeFn (idx (i,k))] with ξ he hs ha
    simpa only [f,hs,Pi.star_apply,ha,starRingEnd_apply] using he
  have hall : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ i : ι, (∑ k,f i k) ξ =
      ∑ k : Fin n, conj ((A.weight ξ:ℂ)*A.row ξ (idx (i,k)))*⟪planeWaveVector Ω ξ,v i k⟫_ℂ := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (f i),ae_all_iff.mpr (h i)] with ξ he hh
    rw [he,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hh k
  rw [partitionRowFactor_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ k,f i k),hall] with ξ he hh
  rw [Finset.sum_apply] at he
  exact he.trans (Finset.sum_congr rfl fun i _ => hh i)
end

end HighDimPolya

end
end

/-! ## Supported Row Gram -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped Classical ENNReal ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

section
variable {d n : ℕ} {ι : Type} [Fintype ι] {label : Type} [Fintype label]
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  {spaces : label → Type} [∀ i,NormedAddCommGroup (spaces i)]
  [∀ i,InnerProductSpace ℂ (spaces i)] [∀ i,CompleteSpace (spaces i)]
  (V : ∀ i,spaces i →ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
  (A : label → FourierUnitRowData d (Fintype.card (ι × Fin n)))
local notation "X" => (PiLp 2 (fun _ : ι => VectorDomainL2 Ω n))
local notation "factor" => (partitionRowFactor (ι := ι) (n := n) Ω)

def supportedRowFactor : X →L[ℂ] PiLp 2 spaces :=
  (PiLp.continuousLinearEquiv 2 ℂ spaces).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (adjoint (V i).toContinuousLinearMap).comp (factor (A i)))

local notation "T" => (supportedRowFactor (ι := ι) (n := n) Ω V A)

omit [Fintype label] in
theorem supportedRowFactor_apply (v : X) (i : label) :
    T v i = adjoint (V i).toContinuousLinearMap (factor (A i) v) := rfl

theorem supportedRowFactor_adjoint_apply (u : PiLp 2 spaces) :
    adjoint T u = ∑ i,adjoint (factor (A i)) (V i (u i)) := by
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,PiLp.inner_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [supportedRowFactor_apply,adjoint_inner_left,adjoint_inner_right]
  rfl

theorem supportedRowFactor_gram (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    (T).comp (adjoint T) = supportedPartitionBlock V
      (fun i j => (domainPositionData hΩ hf).unitRowProduct (A i) (A j)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rw [comp_apply,supportedRowFactor_apply,supportedRowFactor_adjoint_apply,map_sum,map_sum]
  unfold supportedPartitionBlock
  rw [supportedFromEntries_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [comp_apply]
  rw [← partitionRowFactor_product (n := n) (ι := ι) Ω hΩ hf]
  rfl
end

section
variable {d K : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {label : Type} [Fintype label]
  (S : FlatPartitionSystem d ι) (row : label ≃ ι)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
  {spaces : label → Type} [∀ i,NormedAddCommGroup (spaces i)]
  [∀ i,InnerProductSpace ℂ (spaces i)] [∀ i,CompleteSpace (spaces i)]
  (V : ∀ i,spaces i →ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
  (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

local notation "A" => (fun i => S.fourierRow b hb R hR e (row i))
local notation "B" => (fun i => S.referenceFourierRow b hb R hR e (row i))
local notation "factor" => (supportedRowFactor (ι := ι) (n := K+1) Ω V)
local notation "dom" => (domainPositionData hΩ hf)
local notation "ref" => (fun i => isometricCompression (V i) (SignedPositionData.unitRowProduct dom (B i) (B i)))

theorem referenceRowFactor_gram :
    (factor B).comp (adjoint (factor B)) = pairedFiniteBlockDiagonal ref := by
  rw [supportedRowFactor_gram (ι := ι) (n := K+1) Ω V B hΩ hf]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  unfold supportedPartitionBlock
  rw [supportedFromEntries_apply,Fintype.sum_eq_single i]
  · rfl
  intro j hj
  have hz : (dom).unitRowProduct (B i) (B j) = 0 := by
    apply SignedPositionData.unitRowProduct_eq_zero_of_orthogonal
    intro ξ η
    change ⟪S.referenceTensorRow R e (row i) ξ,S.referenceTensorRow R e (row j) η⟫_ℂ = 0
    rw [S.referenceTensorRow_inner,ite_eq_right (row.injective.ne hj.symm),zero_mul]
  dsimp only at hz ⊢
  rw [hz,zero_comp,comp_zero,zero_apply]

theorem rotatedRowFactor_gram :
    (factor A).comp (adjoint (factor A)) = pairedFiniteBlockDiagonal ref +
      supportedPartitionBlock V (fun i j => S.signedBlock dom b hb R hR e (row i) (row j)) := by
  rw [← referenceRowFactor_gram S row hΩ hf V b hb R hR e,
    supportedRowFactor_gram (ι := ι) (n := K+1) Ω V A hΩ hf,
    supportedRowFactor_gram (ι := ι) (n := K+1) Ω V B hΩ hf]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  unfold supportedPartitionBlock
  simp only [add_apply,PiLp.add_apply,supportedFromEntries_apply,FlatPartitionSystem.signedBlock,
    comp_apply,sub_apply,map_sub,Finset.sum_sub_distrib]
  abel
end
end HighDimPolya

end
end

/-! ## Partition Gram Pointwise -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped Classical InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

def partitionAmplitude {d K : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (e : Fin K → Fin d) (v : VectorDomainL2 Ω (K+1)) (ξ : Ambient d) : ℂ :=
  ∑ k : Fin (K+1), conj (gradientLiftDirection R e ξ k) * ⟪planeWaveVector Ω ξ,v k⟫_ℂ

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))

local notation "X" => (PiLp 2 (fun _ : ι => VectorDomainL2 Ω (K+1)))

def sideWeight (inputSide : Bool) (i : ι) (ξ : Ambient d) : ℝ :=
  if inputSide then S.input ξ i else S.output ξ i

theorem sideWeight_measurable (inputSide : Bool) (i : ι) :
    Measurable (S.sideWeight inputSide i) := by
  cases inputSide
  · exact S.output_measurable i
  · exact S.input_measurable i

theorem sideWeight_bound (inputSide : Bool) (i : ι) (ξ : Ambient d) :
    |S.sideWeight inputSide i ξ|≤1 := by
  unfold sideWeight
  split
  · rw [abs_of_nonneg (S.input_bounds ξ i).1]; exact (S.input_bounds ξ i).2
  · rw [abs_of_nonneg (S.output_bounds ξ i).1]; exact (S.output_bounds ξ i).2

def gramRow (inputSide : Bool) (i : ι) :=
  if inputSide then S.fourierRow b hb R hR e i else S.referenceFourierRow b hb R hR e i

def gramAmplitude (inputSide : Bool) (v : X) (i : ι) (ξ : Ambient d) : ℂ :=
  ((b ξ * S.output ξ i : ℝ):ℂ) *
    if inputSide then ∑ j,(S.rotation ξ i j:ℂ)*partitionAmplitude Ω R e (v j) ξ
    else partitionAmplitude Ω R e (v i) ξ

theorem gramAmplitude_coeFn (inputSide : Bool) (v : X) (i : ι) :
    (partitionRowFactor (ι := ι) (n := K+1) Ω (S.gramRow R hR e b hb inputSide i) v :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] S.gramAmplitude Ω R e b inputSide v i := by
  refine (partitionRowFactor_coeFn Ω (S.gramRow R hR e b hb inputSide i) v).mono ?_
  intro ξ h
  refine h.trans ?_
  dsimp only
  cases inputSide
  · rw [Fintype.sum_eq_single i]
    · simp only [gramRow,Bool.false_eq_true,ite_false,referenceFourierRow,referenceTensorRow,
        PiLp.toLp_apply,Equiv.symm_apply_apply,ite_true,map_mul,Complex.conj_ofReal,
        gramAmplitude,partitionAmplitude,Finset.mul_sum,mul_assoc]
    · intro j hj
      simp [gramRow,referenceFourierRow,referenceTensorRow,hj]
  · simp only [gramRow,ite_true,fourierRow,tensorRow,PiLp.toLp_apply,Equiv.symm_apply_apply,
      map_mul,Complex.conj_ofReal,gramAmplitude,partitionAmplitude,Finset.mul_sum,mul_assoc]

theorem gramAmplitude_inner (inputSide : Bool) (v w : X) (ξ : Ambient d)
    {q u : ℝ} (hq : 0≤q) (he : u*b ξ^2=q) :
    (∑ i,⟪S.gramAmplitude Ω R e b inputSide v i ξ,
      (u:ℂ)*S.gramAmplitude Ω R e b inputSide w i ξ⟫_ℂ) =
      ∑ i,⟪((S.sideWeight inputSide i ξ*Real.sqrt q:ℝ):ℂ)*partitionAmplitude Ω R e (v i) ξ,
        ((S.sideWeight inputSide i ξ*Real.sqrt q:ℝ):ℂ)*partitionAmplitude Ω R e (w i) ξ⟫_ℂ := by
  unfold gramAmplitude
  simp_rw [partitionGram_scalar hq he,partitionGram_scalar_sqrt hq]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  cases inputSide
  · rfl
  · exact congrArg ((q:ℂ)*·) (S.rotation_inner ξ (fun i => partitionAmplitude Ω R e (v i) ξ)
      (fun i => partitionAmplitude Ω R e (w i) ξ))
end FlatPartitionSystem
end HighDimPolya

end
end
