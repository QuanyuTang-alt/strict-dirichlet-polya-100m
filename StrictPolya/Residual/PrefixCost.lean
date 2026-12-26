/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Residual.IndexEstimate
public import StrictPolya.Residual.PlanarTests
public import StrictPolya.Residual.TailMoment
public import StrictPolya.Rows.SampleLaw
import Mathlib.Tactic

/-! # An increasing decomposition by successive prefix differences -/

/-! ## The first 1500 coordinates of a random displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}


abbrev Coordinates := Key → ℝ

def coordinates (hd : 100000000 ≤ d) (ξ : Ambient d) : Coordinates :=
  fun j => ξ (key hd j)

theorem coordinates_cont (hd : 100000000 ≤ d) : Continuous (coordinates hd) :=
  continuous_pi fun j => PiLp.continuous_apply 2 _ (key hd j)

def gaussianProduct := Measure.pi fun _ : Key => gaussLaw

instance gaussianProduct_prob : IsProbabilityMeasure gaussianProduct := by
  unfold gaussianProduct;infer_instance

def offsets (hd : 100000000 ≤ d) (ω : Sample d) := coordinates hd (realized hd ω).ρ

theorem offsets_cont (hd : 100000000 ≤ d) : Continuous (offsets hd) :=
  (coordinates_cont hd).comp (Random.ρ_cont hd)

theorem offsets_eq (hd : 100000000 ≤ d) (ω : Sample d) (j : Key) :
    offsets hd ω j = shiftWidth d j * (ω.2 (some (key hd j))).val + residuals hd ω.1 j := by
  change frequencyShift (Random.z ω) (Random.u ω) (key hd j) = _
  simp only [frequencyShift,WithLp.ofLp_toLp]
  rw [ite_eq_left (show (key hd j).val < 1500 from j.isLt)]
  rfl

theorem offsets_bound (hd : 100000000 ≤ d) (ω : Sample d) (j : Key) :
    |offsets hd ω j| ≤ 0.8 := by
  have h := frequencyShift_bound (Random.hz ω) (Random.hu ω) (key hd j)
  exact h.trans ((shiftCap_le hd _).trans (by norm_num))

def missFlag (j : Key) (z x : ℝ) : ℝ≥0∞ :=
  (enlargedMiss j shortRadius).indicator (fun _ => 1) (x-z)

theorem missFlag_meas {α : Type*} [MeasurableSpace α] (j : Key)
    {z x : α → ℝ} (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun a => missFlag j (z a) (x a)) :=
  (measurable_const.indicator (measurableSet_enlargedMiss _ _)).comp (hx.sub hz)

theorem missFlag_one (j : Key) {z x : ℝ} (h : missMid j (x-z)) : missFlag j z x = 1 := by
  refine Set.indicator_of_mem ?_ _
  exact fun hh => h.elim (fun ht => ht.not_ge hh.1) (fun ht => ht.not_ge hh.2)

def missMass (j : Key) (z : ℝ) : ℝ≥0∞ := ∫⁻ x, missFlag j z x ∂gaussLaw

theorem missMass_meas (j : Key) : Measurable (missMass j) :=
  Measurable.lintegral_prod_right (missFlag_meas j measurable_fst measurable_snd)

theorem missMass_eq (j : Key) (z : ℝ) : missMass j z =
    ENNReal.ofReal (∫ x in enlargedMiss j shortRadius, gaussDensity (x+z)) := by
  let S := enlargedMiss j shortRadius
  have hs : MeasurableSet S := measurableSet_enlargedMiss _ _
  have hm : Measurable (fun x : ℝ => x+(-z)) := by fun_prop
  have he (x) : missFlag j z x =
      ((fun x : ℝ => x+(-z)) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) x := by
    simp only [missFlag,← sub_eq_add_neg,S,Set.indicator,mem_preimage]
  unfold missMass
  simp_rw [he]
  rw [lintegral_indicator_const (hs.preimage hm),one_mul,gaussLaw_apply]
  congr 1
  simpa only [neg_add_cancel_right] using setIntegral_add_right
    (fun x => gaussDensity (x+z)) (-z) hs

end StrictPolya.Residual
end
end

/-! ## Misses on any prescribed collection of midpoint coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}


def missCost (s : Finset Key) (ρ : Coordinates) := ∏ j ∈ s, missMass j (ρ j)

theorem missCost_meas (s : Finset Key) : Measurable (missCost s) :=
  Finset.measurable_fun_prod (f:=fun j (ρ : Coordinates) => missMass j (ρ j)) s
    fun j _ => (missMass_meas j).comp (measurable_pi_apply j)

theorem missMass_average (hd : 100000000 ≤ d) (j : Key) {e : ℝ} (he : |e| ≤ 0.00025) :
    (∫⁻ b : Main, missMass j (shiftWidth d j * b.val + e) ∂mainLaw) ≤
      ENNReal.ofReal 0.805 := by
  let t := shiftWidth d j
  let f (x : ℝ) := ∫ y in enlargedMiss j shortRadius, gaussDensity (y+(t*x+e))
  have h (x : ℝ) : missMass j (t*x+e) = ENNReal.ofReal (f x) := missMass_eq _ _
  have hf (x : ℝ) : 0 ≤ f x := integral_nonneg fun _ => (gaussDensity_pos _).le
  have hm : Measurable f := by
    have hm : Measurable fun x : ℝ => missMass j (t*x+e) :=
      (missMass_meas _).comp (by fun_prop)
    have hh := hm.ennreal_toReal
    simp_rw [h,ENNReal.toReal_ofReal (hf _)] at hh
    exact hh
  have hi : Integrable (fun b : Main => f b.val) mainLaw := by
    apply Integrable.of_bound (hm.comp measurable_subtypeVal).aestronglyMeasurable 1
    exact Eventually.of_forall fun b => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hf _)]
      exact translated_probability_le_one _ _
  simp_rw [show ∀ b : Main, missMass j (shiftWidth d j * b.val + e) =
      ENNReal.ofReal (f b.val) from fun b => h _]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun b => hf _),
    Random.main_integral f,integral_shiftLaw]
  exact ENNReal.ofReal_le_ofReal
    (averaged_miss_enlarged hd j he (δ:=shortRadius) (by norm_num [shortRadius])).le

theorem missCost_average (hd : 100000000 ≤ d) (s : Finset Key) :
    (∫⁻ ω, missCost s (offsets hd ω) ∂law d) ≤ ENNReal.ofReal (0.805^s.card) := by
  rw [law,lintegral_prod (fun ω => missCost s (offsets hd ω)) (((missCost_meas s).comp (offsets_cont hd).measurable).aemeasurable)]
  refine le_trans (lintegral_mono (g:=fun _ => ENNReal.ofReal (0.805^s.card)) ?_) ?_
  · intro a
    let f (j : Key) (b : Main) := missMass j (shiftWidth d j * b.val + residuals hd a j)
    let e (j : Key) := some (key hd j)
    have hm (j : Key) : Measurable (f j) := (missMass_meas j).comp (by fun_prop)
    have he : Function.Injective e := (Option.some_injective _).comp (key_injective hd)
    have he' (y : Index d → Main) : missCost s (offsets hd (a,y)) = ∏ j ∈ s, f j (y (e j)) :=
      Finset.prod_congr rfl fun j _ => congrArg _ (offsets_eq hd (a,y) j)
    simp_rw [he']
    rw [lintegral_distinct_product mainLaw he f hm]
    refine (Finset.prod_le_prod fun j _ => missMass_average hd j
      (residuals_bound hd a j)).trans_eq ?_
    rw [Finset.prod_const,ENNReal.ofReal_pow (by norm_num)]
  · rw [lintegral_const,measure_univ,mul_one]

end StrictPolya.Residual
end
end

/-! ## Disjoint sets of determinant and miss coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}


def heads (m : ℕ) := Finset.univ.filter fun i : Key => i.val < m

@[simp] theorem mem_heads {j : Key} {m : ℕ} : j ∈ heads m ↔ j.val < m := by simp [heads]

theorem heads_card {m : ℕ} (hm : m ≤ 1500) : (heads m).card = m := by
  rcases lt_or_eq_of_le hm with hm|rfl
  · have h : heads m = Finset.Iio (⟨m,hm⟩ : Key) := by
      ext i
      rw [mem_heads,Finset.mem_Iio]
      rfl
    rw [h,Fin.card_Iio]
  have h : heads 1500 = Finset.univ := Finset.eq_univ_of_forall fun i => mem_heads.mpr i.isLt
  rw [h,Finset.card_fin]

theorem heads_subset {m m' : ℕ} (h : m ≤ m') : heads m ⊆ heads m' :=
  fun _ hj => mem_heads.mpr ((mem_heads.mp hj).trans_le h)

theorem heads_succ {m : ℕ} (hm : m < 1500) :
    heads (m+1) = insert (⟨m,hm⟩ : Key) (heads m) := by
  ext j
  rw [mem_heads,Finset.mem_insert,mem_heads,Fin.ext_iff]
  dsimp
  omega

def partners (k : Key) := Finset.univ.image (mate k)

@[simp] theorem mem_partners {k j : Key} :
    j ∈ partners k ↔ ∃ l, mate k l = j := by simp [partners]

theorem partners_card (k : Key) : (partners k).card = 12 :=
  (Finset.card_image_of_injective _ (mate_injective k)).trans (Finset.card_fin _)

theorem not_partner (k : Key) : k ∉ partners k := by
  simp [mate_ne]

def prior (k : Key) (m : ℕ) := heads m \ insert k (partners k)

theorem prior_subset (k : Key) (m : ℕ) : prior k m ⊆ heads m :=
  fun _ hj => (Finset.mem_sdiff.mp hj).1

theorem prior_card (k : Key) {m : ℕ} (hm : m ≤ 1500) : m ≤ (prior k m).card + 13 := by
  have h := Finset.card_le_card_sdiff_add_card (s:=heads m) (t:=insert k (partners k))
  rw [heads_card hm,Finset.card_insert_of_notMem (not_partner k),partners_card] at h
  exact h

theorem prior_disjoint (k : Key) (m : ℕ) : Disjoint (partners k) (prior k m) :=
  Finset.disjoint_left.mpr fun _ hj hi => (Finset.mem_sdiff.mp hi).2
    (Finset.mem_insert_of_mem hj)

theorem prior_ne (k : Key) (m : ℕ) : k ∉ prior k m :=
  fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)

theorem prior_zero (k : Key) : prior k 0 = ∅ := by simp [prior,heads]

theorem prior_first (k : Key) (hk : k.val < 1488) : prior k k.val = heads k.val := by
  refine Finset.Subset.antisymm (prior_subset _ _) ?_
  intro j hj
  have h := mem_heads.mp hj
  apply Finset.mem_sdiff.mpr
  refine ⟨hj,fun ht => ?_⟩
  rcases Finset.mem_insert.mp ht with rfl | h'
  · exact Nat.lt_irrefl _ h
  obtain ⟨l,rfl⟩ := mem_partners.mp h'
  change (k.val+1+l.val)%1500 < k.val at h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

def tested (k : Key) (m : ℕ) := partners k ∪ prior k m

theorem not_tested (k : Key) (m : ℕ) : k ∉ tested k m :=
  fun h => (Finset.mem_union.mp h).elim (not_partner k) (prior_ne k m)

end StrictPolya.Residual
end
end

/-! ## Joint necessary conditions on partner and earlier coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}


def failureFlag (n : ℕ) (a x y : ℝ) : ℝ≥0∞ :=
  (failureSet n (a*x) x).indicator (fun _ => 1) y

theorem failureFlag_meas {α : Type*} [MeasurableSpace α] (n : ℕ)
    {a x y : α → ℝ} (ha : Measurable a) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun p => failureFlag n (a p) (x p) (y p) := by
  have hm : MeasurableSet {p | y p ∈ failureSet n (a p*x p) (x p)} := by
    cases n with
    | zero => simp [failureSet]
    | succ n =>
      simp only [failureSet,mem_ofPred_eq]
      exact measurableSet_le (by fun_prop) (by fun_prop)
  exact Measurable.ite hm measurable_const measurable_const

theorem failureFlag_mean (n : ℕ) (a x : ℝ) :
    (∫⁻ y, failureFlag n a x y ∂gaussLaw) ≤ ENNReal.ofReal (failRoot n x) := by
  have hm : MeasurableSet (failureSet n (a*x) x) := by
    cases n with
    | zero => simp [failureSet]
    | succ n =>
      rw [failureSet]
      exact measurableSet_le (by fun_prop) (by fun_prop)
  unfold failureFlag
  rw [lintegral_indicator_const hm,one_mul]
  exact gaussLaw_fail _ _ _

def conditionFlag (n : ℕ) (k : Key) (v ρ : Coordinates) (x : ℝ) (j : Key) (y : ℝ) :=
  if j ∈ partners k then failureFlag n (v j/v k) x y else missFlag j (ρ j) y

theorem conditionFlag_meas {α : Type*} [MeasurableSpace α] (n : ℕ) (k j : Key)
    {v ρ : α → Coordinates} {x y : α → ℝ} (hv : Measurable v) (hρ : Measurable ρ)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => conditionFlag n k (v a) (ρ a) (x a) j (y a) := by
  unfold conditionFlag
  by_cases hj : j ∈ partners k
  · simp only [ite_eq_left hj]
    exact failureFlag_meas n (by fun_prop) hx hy
  simp only [ite_eq_right hj]
  exact missFlag_meas j (by fun_prop) hy

def necessary (n : ℕ) (k : Key) (m : ℕ) (v ρ z : Coordinates) :=
  ∏ j ∈ tested k m, conditionFlag n k v ρ (z k) j (z j)

theorem necessary_meas {α : Type*} [MeasurableSpace α] (n : ℕ) (k : Key) (m : ℕ)
    {v ρ z : α → Coordinates} (hv : Measurable v) (hρ : Measurable ρ) (hz : Measurable z) :
    Measurable fun a => necessary n k m (v a) (ρ a) (z a) :=
  Finset.measurable_fun_prod (f:=fun j a => conditionFlag n k (v a) (ρ a) (z a k) j (z a j))
    _ fun j _ => conditionFlag_meas n k j hv hρ
      ((measurable_pi_apply k).comp hz) ((measurable_pi_apply j).comp hz)

theorem necessary_one {I : Board} {ξ η : Ambient d} {ω : Sample d} {m : ℕ}
    (h : I.award hd n ω ξ η) (hm : ∀ j ∈ heads m,
      missMid j ((ξ (key hd j)+η (key hd j))/2)) :
    necessary n I.1 m (coordinates hd (ξ-η)) (offsets hd ω)
      (coordinates hd (midShift ξ η (realized hd ω).ρ)) = 1 := by
  refine Finset.prod_eq_one fun j hj => ?_
  unfold conditionFlag
  split
  · rename_i h'
    obtain ⟨l,rfl⟩ := mem_partners.mp h'
    exact Set.indicator_of_mem (award_failure h l) _
  · rename_i h'
    apply missFlag_one
    have hh := hm j (prior_subset _ _ ((Finset.mem_union.mp hj).resolve_left h'))
    simpa only [coordinates,offsets,midShift,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,add_sub_cancel_right,one_div,inv_mul_eq_div] using hh

theorem conditionFlag_product (n : ℕ) (k : Key) (m : ℕ) (v ρ : Coordinates) (x : ℝ) :
    (∏ j ∈ tested k m, ∫⁻ y, conditionFlag n k v ρ x j y ∂gaussLaw) ≤
      ENNReal.ofReal (failBound n x) * missCost (prior k m) ρ := by
  rw [tested,Finset.prod_union (prior_disjoint k m)]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod (g:=fun _ => ENNReal.ofReal (failRoot n x)) fun j hj => ?_).trans_eq ?_
    · simp only [conditionFlag,ite_eq_left hj]
      exact failureFlag_mean n _ x
    · rw [Finset.prod_const,partners_card,← ENNReal.ofReal_pow (failRoot_nonneg n x),
        failRoot_pow]
  · apply le_of_eq
    refine Finset.prod_congr rfl fun j hj => ?_
    have h : j ∉ partners k := Finset.disjoint_right.mp (prior_disjoint k m) hj
    simp only [conditionFlag,ite_eq_right h]
    rfl

end StrictPolya.Residual
end
end

/-! ## Conditioning a determinant test on its maximizing coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 60000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}


theorem gaussian_update (k : Key) {f : Coordinates → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂gaussianProduct) =
      ∫⁻ x, ∫⁻ z, f (Function.update z k x) ∂gaussianProduct ∂gaussLaw := by
  have h := Random.update_preserving (fun _ : Key => gaussLaw) k
  rw [gaussianProduct,← h.lintegral_comp hf,lintegral_prod_symm (fun a => f (Function.update a.1 k a.2)) (hf.comp h.measurable).aemeasurable]

theorem gaussian_distinct (s : Finset Key) (f : Key → ℝ → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z, ∏ j ∈ s, f j (z j) ∂gaussianProduct) = ∏ j ∈ s, ∫⁻ x, f j x ∂gaussLaw :=
  lintegral_distinct_product gaussLaw Function.injective_id f hf s

theorem necessary_update (n : ℕ) (k : Key) (m : ℕ) (v ρ : Coordinates) (x : ℝ) :
    (∫⁻ z, necessary n k m v ρ (Function.update z k x) ∂gaussianProduct) ≤
      ENNReal.ofReal (failBound n x) * missCost (prior k m) ρ := by
  have he (z : Coordinates) : necessary n k m v ρ (Function.update z k x) =
      ∏ j ∈ tested k m, conditionFlag n k v ρ x j (z j) := by
    rw [necessary,Function.update_self]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hne : j ≠ k := by
      rintro rfl
      exact not_tested j m hj
    rw [Function.update_of_ne hne]
  have hm (j : Key) : Measurable (conditionFlag n k v ρ x j) :=
    conditionFlag_meas n k j (measurable_const (a:=v)) (measurable_const (a:=ρ))
      (measurable_const (a:=x)) measurable_id
  simp_rw [he]
  rw [gaussian_distinct _ _ hm]
  exact conditionFlag_product n k m v ρ x

attribute [local irreducible] necessary missCost

theorem necessary_mean (n : ℕ) (k : Key) (m : ℕ) (v ρ : Coordinates) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, necessary n k m v ρ z * f (z k) ∂gaussianProduct) ≤
      (∫⁻ x, ENNReal.ofReal (failBound n x) * f x ∂gaussLaw) * missCost (prior k m) ρ := by
  have hm := necessary_meas n k m (measurable_const (a:=v)) (measurable_const (a:=ρ))
    (measurable_id (α:=Coordinates))
  simp only [id_eq] at hm
  have hg : Measurable (fun z => necessary n k m v ρ z * f (z k)) :=
    hm.mul (hf.comp (measurable_pi_apply k))
  have hl : Measurable (fun x => ENNReal.ofReal (failBound n x) * f x) :=
    (failBound_cont n).measurable.ennreal_ofReal.mul hf
  rw [gaussian_update k hg, ← lintegral_mul_const _ hl]
  apply lintegral_mono
  intro x
  simp only [Function.update_self]
  have hu : Measurable (fun z : Coordinates => Function.update z k x) := by fun_prop
  rw [lintegral_mul_const _ (show Measurable (fun z => necessary n k m v ρ (Function.update z k x)) from hm.comp hu),mul_right_comm (ENNReal.ofReal _)]
  exact mul_le_mul_left (necessary_update n k m v ρ x) _

theorem necessary_average (hd : 100000000 ≤ d) (n : ℕ) (k : Key) (m : ℕ)
    (v : Coordinates) (f : Sample d → ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (hf : ∀ ω, Measurable (f ω))
    (hC : ∀ ω, (∫⁻ x, ENNReal.ofReal (failBound n x) * f ω x ∂gaussLaw) ≤ C) :
    (∫⁻ ω, ∫⁻ z, necessary n k m v (offsets hd ω) z * f ω (z k) ∂gaussianProduct ∂law d) ≤
      C * ENNReal.ofReal (0.805^(prior k m).card) := by
  have hm := (missCost_meas (prior k m)).comp (offsets_cont hd).measurable
  simp only [Function.comp_def] at hm
  refine le_trans ?_ (mul_le_mul_right (missCost_average hd (prior k m)) C)
  rw [← lintegral_const_mul C hm]
  exact lintegral_mono fun ω => (necessary_mean n k m v (offsets hd ω) (hf ω)).trans
    (mul_le_mul_left (hC ω) _)

end StrictPolya.Residual
end
end

/-! ## Summing the assigned cost before averaging the frame -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 80000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested


def payout (u : Bool) (k : Key) (v ρ : Coordinates) (x : ℝ) : ℝ≥0∞ :=
  if u then localTest k (ρ k) |v k| x else 1

def payoutMass (u : Bool) (n : ℕ) := if u then edgeMass n else allMass n

def payoutPrice (u : Bool) (k : Key) (v : Coordinates) :=
  if u then localPrice |v k| else 1

theorem payoutPrice_nonneg (u : Bool) (k : Key) (v : Coordinates) :
    0 ≤ payoutPrice u k v := by
  cases u
  · exact zero_le_one
  · exact localPrice_nonneg _

theorem payoutMass_nonneg (u : Bool) (n : ℕ) : 0 ≤ payoutMass u n := by
  cases u
  · exact allMass_nonneg _
  · exact edgeMass_nonneg _

theorem payout_meas {α : Type*} [MeasurableSpace α] (u : Bool) (k : Key)
    {v ρ : α → Coordinates} {x : α → ℝ} (hv : Measurable v) (hρ : Measurable ρ)
    (hx : Measurable x) :
    Measurable fun a => payout u k (v a) (ρ a) (x a) := by
  cases u
  · exact measurable_const
  · exact localTest_meas _ ((measurable_pi_apply k).comp hρ) ((measurable_pi_apply k).comp hv).abs hx

theorem payout_mean (hd : 100000000 ≤ d) (n : ℕ) (u : Bool) (k : Key)
    (v : Coordinates) (ω : Sample d) :
    (∫⁻ x, ENNReal.ofReal (failBound n x) * payout u k v (offsets hd ω) x ∂gaussLaw) ≤
      ENNReal.ofReal (payoutMass u n) * ENNReal.ofReal (payoutPrice u k v) := by
  cases u
  · simp only [payout,payoutMass,payoutPrice,Bool.false_eq_true,ite_false,
      ENNReal.ofReal_one,mul_one,weighted_gauss]
    exact le_rfl
  · exact localTest_mean n _ (offsets_bound hd ω k) (abs_nonneg _)

theorem payout_total (u : Bool) :
    (∑' n, ENNReal.ofReal (scaleCost n) * ENNReal.ofReal (payoutMass u n)) ≤
      ENNReal.ofReal 1.7 := by
  cases u
  · exact scales_all
  · exact scales_edge

def scaleSum (u : Bool) (k : Key) (m : ℕ) (v ρ z : Coordinates) :=
  ∑' n : ℕ, ENNReal.ofReal (charge n k) * (necessary n k m v ρ z * payout u k v ρ (z k))

theorem scaleSum_meas {α : Type*} [MeasurableSpace α] (u : Bool) (k : Key) (m : ℕ)
    {v ρ z : α → Coordinates} (hv : Measurable v) (hρ : Measurable ρ) (hz : Measurable z) :
    Measurable fun a => scaleSum u k m (v a) (ρ a) (z a) :=
  Measurable.tsum fun n => measurable_const.mul ((necessary_meas n k m hv hρ hz).mul
    (payout_meas u k hv hρ ((measurable_pi_apply k).comp hz)))

theorem scaleSum_ge {n : ℕ} {v ρ z : Coordinates} {k : Key} {m : ℕ}
    (u : Bool) (h : necessary n k m v ρ z = 1) :
    ENNReal.ofReal (charge n k) * payout u k v ρ (z k) ≤ scaleSum u k m v ρ z := by
  unfold scaleSum
  apply le_trans _ (le_tsum _ n)
  rw [h,one_mul]

def rate (k : Key) (m : ℕ) := (0.805:ℝ)^(prior k m).card / weight k ^ 2

theorem rate_pos (k : Key) (m : ℕ) : 0 < rate k m :=
  div_pos (pow_pos (by norm_num : (0:ℝ) < 0.805) (prior k m).card) (pow_pos (weight_pos k) 2)

theorem charge_decomp (n : ℕ) (k : Key) (m : ℕ) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (0.805^(prior k m).card) =
      ENNReal.ofReal (scaleCost n) * ENNReal.ofReal (rate k m) := by
  rw [← ENNReal.ofReal_mul (charge_pos _ _).le, ← ENNReal.ofReal_mul (scaleCost_pos _).le]
  unfold charge scaleCost rate
  exact congrArg ENNReal.ofReal (div_mul_eq_mul_div _ _ _ |>.trans (mul_div_assoc _ _ _))

end StrictPolya.Residual
end
end

/-! ## The conditional scale bound with its angular cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested


abbrev midLaw (d : ℕ) := (law d).prod gaussianProduct

def scaleBudget (u : Bool) (k : Key) (m : ℕ) (v : Coordinates) :=
  1.7 * rate k m * payoutPrice u k v

theorem scaleBudget_nonneg (u : Bool) (k : Key) (m : ℕ) (v : Coordinates) :
    0 ≤ scaleBudget u k m v :=
  mul_nonneg (mul_nonneg (by norm_num) (rate_pos k m).le) (payoutPrice_nonneg u k v)

theorem scaleBudget_meas (u : Bool) (k : Key) (m : ℕ) : Measurable (scaleBudget u k m) := by
  cases u
  · change Measurable (fun _ : Coordinates => 1.7 * rate k m * (1:ℝ))
    exact measurable_const
  · exact measurable_const.mul
      (localPrice_cont.measurable.comp (measurable_pi_apply k).abs)

theorem scaleBudget_mono (u : Bool) (k : Key) (m : ℕ) {v w : Coordinates}
    (h : ∀ j, |v j| ≤ |w j|) : scaleBudget u k m v ≤ scaleBudget u k m w := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (rate_pos k m).le)
  cases u
  · exact le_rfl
  · exact localPrice_mono (h k)

theorem scale_average (hd : 100000000 ≤ d) (u : Bool) (k : Key) (m : ℕ) (v : Coordinates) :
    (∫⁻ p, scaleSum u k m v (offsets hd p.1) p.2 ∂midLaw d) ≤
      ENNReal.ofReal (scaleBudget u k m v) := by
  let f (n : ℕ) (p : Sample d × Coordinates) :=
    necessary n k m v (offsets hd p.1) p.2 * payout u k v (offsets hd p.1) (p.2 k)
  have hm (n : ℕ) : Measurable (f n) :=
    (necessary_meas n k m measurable_const ((offsets_cont hd).measurable.comp measurable_fst)
      measurable_snd).mul (payout_meas u k measurable_const
        ((offsets_cont hd).measurable.comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd))
  have h (n : ℕ) :
      (∫⁻ p, f n p ∂midLaw d) ≤
        ENNReal.ofReal (payoutMass u n) * ENNReal.ofReal (payoutPrice u k v) *
          ENNReal.ofReal (0.805^(prior k m).card) := by
    rw [lintegral_prod _ (hm n).aemeasurable]
    exact necessary_average hd n k m v (fun ω => payout u k v (offsets hd ω)) _
      (fun ω => payout_meas u k measurable_const measurable_const measurable_id)
      (payout_mean hd n u k v)
  let g (n : ℕ) (p : Sample d × Coordinates) := ENNReal.ofReal (charge n k) * f n p
  have hg (n : ℕ) : Measurable (g n) := measurable_const.mul (hm n)
  change (∫⁻ p, ∑' n, g n p ∂midLaw d) ≤ _
  rw [lintegral_tsum (f:=g) (fun n => (hg n).aemeasurable), scaleBudget,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) (rate_pos _ _).le),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.7)]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (payout_total u) _) _)
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  unfold g
  rw [lintegral_const_mul _ (hm n)]
  refine (mul_le_mul_right (h n) _).trans_eq ?_
  rw [mul_left_comm,charge_decomp]
  ring

end StrictPolya.Residual
end
end

/-! ## Measurable midpoint estimates with increasing angular costs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested
attribute [local irreducible] scaleSum


/-- A displacement norm together with its initial frame coordinates. -/
abbrev AngularPoint := ℝ × Coordinates

structure AngularEstimate where
  value : AngularPoint → Coordinates → Coordinates → ℝ≥0∞
  cost : AngularPoint → ℝ
  measurable : Measurable (fun a : AngularPoint × Coordinates × Coordinates =>
    value a.1 a.2.1 a.2.2)
  cost_meas : Measurable cost
  nonneg : ∀ p, 0 ≤ cost p
  mono : ∀ x v w, (∀ i, |v i| ≤ |w i|) → cost (x,v) ≤ cost (x,w)
  mean : ∀ {d : ℕ} (hd : 100000000 ≤ d) (p : AngularPoint),
    (∫⁻ a, value p (offsets hd a.1) a.2 ∂midLaw d) ≤ ENNReal.ofReal (cost p)

namespace AngularEstimate

theorem value_meas (E : AngularEstimate) {α : Type*} [MeasurableSpace α]
    {p : α → AngularPoint} {ρ z : α → Coordinates}
    (hp : Measurable p) (hρ : Measurable ρ) (hz : Measurable z) :
    Measurable fun a => E.value (p a) (ρ a) (z a) :=
  E.measurable.comp (hp.prodMk (hρ.prodMk hz))

theorem point_meas (E : AngularEstimate) (hd : 100000000 ≤ d) (p : AngularPoint) :
    Measurable fun a : Sample d × Coordinates => E.value p (offsets hd a.1) a.2 :=
  E.value_meas measurable_const ((offsets_cont hd).measurable.comp measurable_fst) measurable_snd

def basic (u : Bool) (k : Key) (m : ℕ) : AngularEstimate where
  value p := scaleSum u k m p.2
  cost p := scaleBudget u k m p.2
  measurable := scaleSum_meas u k m measurable_fst.snd measurable_snd.fst measurable_snd.snd
  cost_meas := (scaleBudget_meas u k m).comp measurable_snd
  nonneg _ := scaleBudget_nonneg _ _ _ _
  mono _ _ _ := scaleBudget_mono _ _ _
  mean hd p := scale_average hd u k m p.2

def weighted (E : AngularEstimate) (f : AngularPoint → ℝ)
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hi : ∀ (x : ℝ) (v w : Coordinates), (∀ i, |v i| ≤ |w i|) → f (x,v) ≤ f (x,w)) :
    AngularEstimate where
  value p ρ z := E.value p ρ z * ENNReal.ofReal (f p)
  cost p := E.cost p * f p
  measurable := E.measurable.mul (hm.comp measurable_fst).ennreal_ofReal
  cost_meas := E.cost_meas.mul hm
  nonneg p := mul_nonneg (E.nonneg p) (hn p)
  mono x v w h := mul_le_mul (E.mono x v w h) (hi x v w h) (hn _) (E.nonneg _)
  mean hd p := by
    rw [lintegral_mul_const _ (E.point_meas hd p), ENNReal.ofReal_mul (E.nonneg p)]
    exact mul_le_mul_left (E.mean hd p) _

def add (E F : AngularEstimate) : AngularEstimate where
  value p ρ z := E.value p ρ z + F.value p ρ z
  cost p := E.cost p + F.cost p
  measurable := E.measurable.add F.measurable
  cost_meas := E.cost_meas.add F.cost_meas
  nonneg p := add_nonneg (E.nonneg p) (F.nonneg p)
  mono x v w h := add_le_add (E.mono x v w h) (F.mono x v w h)
  mean hd p := by
    rw [lintegral_add_left (E.point_meas hd p), ENNReal.ofReal_add (E.nonneg p) (F.nonneg p)]
    exact add_le_add (E.mean hd p) (F.mean hd p)

def sum {ι : Type} (s : Finset ι) (E : ι → AngularEstimate) : AngularEstimate where
  value p ρ z := ∑ i ∈ s, (E i).value p ρ z
  cost p := ∑ i ∈ s, (E i).cost p
  measurable := Finset.measurable_sum s fun i _ => (E i).measurable
  cost_meas := Finset.measurable_sum s fun i _ => (E i).cost_meas
  nonneg p := Finset.sum_nonneg fun i _ => (E i).nonneg p
  mono x v w h := Finset.sum_le_sum fun i _ => (E i).mono x v w h
  mean hd p := by
    rw [lintegral_finsetSum _ (fun i _ => (E i).point_meas hd p),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => (E i).nonneg p)]
    exact Finset.sum_le_sum fun i _ => (E i).mean hd p

theorem value_le_sum {ι : Type} {s : Finset ι} {i : ι} (hi : i ∈ s) (E : ι → AngularEstimate)
    (p : AngularPoint) (ρ z : Coordinates) :
    (E i).value p ρ z ≤ (sum s E).value p ρ z :=
  Finset.single_le_sum (f:=fun j => (E j).value p ρ z) (fun _ _ => bot_le) hi

end AngularEstimate

end StrictPolya.Residual
end
end

/-! ## Magnitudes of prefixes after removing the selected squares -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested
attribute [local irreducible] scaleSum


def exceeds (k : Key) (s : ℝ) (v : Coordinates) : ℝ := if s ≤ |v k| then 1 else 0

theorem exceeds_meas (k : Key) (s : ℝ) : Measurable (exceeds k s) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply k).abs)
    measurable_const measurable_const

theorem exceeds_nonneg (k : Key) (s : ℝ) (v : Coordinates) : 0 ≤ exceeds k s v := by
  unfold exceeds;split <;> norm_num

theorem exceeds_mono (k : Key) (s : ℝ) {v w : Coordinates} (h : ∀ j, |v j| ≤ |w j|) :
    exceeds k s v ≤ exceeds k s w := by
  unfold exceeds
  split_ifs <;> norm_num
  linarith only [h k,‹s ≤ |v k|›,‹¬s ≤ |w k|›]

def magnitude (s : Finset Key) (v : Coordinates) := ∑ i ∈ s, (v i)^2

theorem magnitude_nonneg (s : Finset Key) (v : Coordinates) :
    0 ≤ magnitude s v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem magnitude_meas (s : Finset Key) : Measurable (magnitude s) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

theorem magnitude_mono (s : Finset Key) {v w : Coordinates} (h : ∀ j, |v j| ≤ |w j|) :
    magnitude s v ≤ magnitude s w := Finset.sum_le_sum fun _ _ => sq_le_sq.mpr (h _)

theorem magnitude_subset {s t : Finset Key} (h : s ⊆ t) (v : Coordinates) :
    magnitude s v ≤ magnitude t v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

def coefficient (m : ℕ) := (130+8*(m:ℝ))*turnRate^2

theorem coefficient_nonneg (m : ℕ) : 0 ≤ coefficient m := by unfold coefficient;positivity

theorem coefficient_mono : Monotone coefficient := by
  intro m n h
  unfold coefficient
  gcongr

theorem coefficient_bound (m : ℕ) :
    (7+2.2*√(m:ℝ))^2 * turnRate^2 ≤ coefficient m := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (√(m:ℝ) - 5)]

def remaining (s : Finset Key) (m : ℕ) := heads m \ s

theorem remaining_subset (s : Finset Key) {m n : ℕ} (h : m ≤ n) :
    remaining s m ⊆ remaining s n := by
  intro j hj
  exact Finset.mem_sdiff.mpr ⟨heads_subset h (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩

theorem remaining_card (s : Finset Key) (m : ℕ) : (remaining s m).card ≤ m := by
  rcases le_total m 1500 with h|h
  · exact (Finset.card_le_card (show remaining s m ⊆ heads m from
      fun _ hj => (Finset.mem_sdiff.mp hj).1)).trans_eq (heads_card h)
  exact (Finset.card_le_univ _).trans ((Fintype.card_fin 1500).le.trans h)

theorem magnitude_separated (s : Finset Key) (m : ℕ) {v : Coordinates}
    (hv : ∀ j, |v j| < 2*shortRadius) :
    magnitude (heads m) v ≤ magnitude (remaining s m) v + s.card * (4*shortRadius^2) := by
  have hs : heads m ⊆ heads m ∪ s := Finset.subset_union_left
  refine (magnitude_subset hs v).trans ?_
  rw [show heads m ∪ s = remaining s m ∪ s by unfold remaining;exact
    Finset.sdiff_union_self_eq_union.symm]
  rw [magnitude,Finset.sum_union (show Disjoint (remaining s m) s from Finset.sdiff_disjoint),magnitude]
  apply add_le_add_right
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (hv j).le 2,sq_abs (v j)]

end StrictPolya.Residual
end
end

/-! ## Prefix Cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested
attribute [local irreducible] scaleSum
attribute [local irreducible] magnitude


def added (k : Key) (m : ℕ) := remaining {k} (m+1) \ remaining {k} m

theorem added_subset (k : Key) (m : ℕ) : added k m ⊆ remaining {k} (m+1) :=
  fun _ hj => (Finset.mem_sdiff.mp hj).1

theorem remaining_ne {k j : Key} {m : ℕ} (hj : j ∈ remaining {k} m) : j ≠ k :=
  fun h => (Finset.mem_sdiff.mp (show j ∈ heads m \ {k} from hj)).2
    (Finset.mem_singleton.mpr h)

theorem added_card (k : Key) {m : ℕ} (hm : m < 1500) : (added k m).card ≤ 1 := by
  suffices added k m ⊆ {(⟨m,hm⟩ : Key)} by
    exact (Finset.card_le_card this).trans_eq (Finset.card_singleton _)
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
  change j ∈ heads (m+1) \ {k} at h₁
  change j ∉ heads m \ {k} at h₂
  rw [heads_succ hm] at h₁
  rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h₁).1 with rfl|h
  · exact Finset.mem_singleton_self _
  exact (h₂ (Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp h₁).2⟩)).elim

attribute [local irreducible] remaining

def prefixCost (k : Key) (m : ℕ) (v : Coordinates) :=
  coefficient m * (magnitude (remaining {k} m) v + 4*shortRadius^2)

theorem prefixCost_nonneg (k : Key) (m : ℕ) (v : Coordinates) : 0 ≤ prefixCost k m v :=
  mul_nonneg (coefficient_nonneg m) (add_nonneg (magnitude_nonneg _ _) (by positivity))

theorem prefixCost_meas (k : Key) (m : ℕ) : Measurable (prefixCost k m) :=
  measurable_const.mul ((magnitude_meas (remaining {k} m)).add_const _)

theorem prefixCost_mono (k : Key) (m : ℕ) {v w : Coordinates} (h : ∀ j, |v j| ≤ |w j|) :
    prefixCost k m v ≤ prefixCost k m w :=
  mul_le_mul_of_nonneg_left (add_le_add_left (magnitude_mono _ h) _) (coefficient_nonneg _)

theorem prefixCost_index (k : Key) (v : Coordinates) {m n : ℕ} (h : m ≤ n) :
    prefixCost k m v ≤ prefixCost k n v :=
  mul_le_mul (coefficient_mono h)
    (add_le_add_left (magnitude_subset (remaining_subset {k} h) v) _)
    (add_nonneg (magnitude_nonneg _ _) (by positivity)) (coefficient_nonneg _)

def addedCost (k : Key) (m : ℕ) (v : Coordinates) :=
  8*turnRate^2 * (magnitude (remaining {k} m) v + 4*shortRadius^2) +
    coefficient (m+1) * magnitude (added k m) v

theorem addedCost_nonneg (k : Key) (m : ℕ) (v : Coordinates) : 0 ≤ addedCost k m v :=
  add_nonneg (mul_nonneg (by positivity)
    (add_nonneg (magnitude_nonneg _ _) (by positivity)))
    (mul_nonneg (coefficient_nonneg _) (magnitude_nonneg _ _))

theorem addedCost_meas (k : Key) (m : ℕ) : Measurable (addedCost k m) :=
  (measurable_const.mul ((magnitude_meas (remaining {k} m)).add_const _)).add
    (measurable_const.mul (magnitude_meas (added k m)))

theorem addedCost_mono (k : Key) (m : ℕ) {v w : Coordinates} (h : ∀ j, |v j| ≤ |w j|) :
    addedCost k m v ≤ addedCost k m w :=
  add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left (magnitude_mono _ h) _)
    (by positivity)) (mul_le_mul_of_nonneg_left (magnitude_mono _ h) (coefficient_nonneg _))

theorem addedCost_eq (k : Key) (m : ℕ) (v : Coordinates) :
    addedCost k m v = prefixCost k (m+1) v - prefixCost k m v := by
  have h : magnitude (added k m) v + magnitude (remaining {k} m) v =
      magnitude (remaining {k} (m+1)) v := by
    unfold magnitude added
    exact Finset.sum_sdiff (remaining_subset {k} (Nat.le_succ m))
  rw [addedCost,prefixCost,prefixCost,← h]
  unfold coefficient
  push_cast
  ring

theorem prefixCost_sum (k : Key) (m l : ℕ) (v : Coordinates) :
    prefixCost k (m+l) v = prefixCost k m v +
      ∑ j ∈ Finset.range l, addedCost k (m+j) v := by
  have h := Finset.sum_range_sub (fun j => prefixCost k (m+j) v) l
  simp_rw [addedCost_eq]
  simp only [← Nat.add_assoc,Nat.add_zero] at h
  rw [h]
  ring

end StrictPolya.Residual
end
end
