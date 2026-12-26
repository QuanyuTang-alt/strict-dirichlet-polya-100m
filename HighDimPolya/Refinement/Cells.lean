/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Blocks
import Mathlib.Tactic

/-! # Voronoi cells, cones and grafting -/

/-! ## Signed Fourier Row Perturbation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Real InnerProductSpace ComplexConjugate Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

lemma weightedFourierPhaseRow_add {d : ℕ} (f g : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) :
    weightedFourierPhaseRow (f+g) x=weightedFourierPhaseRow f x+weightedFourierPhaseRow g x := by
  apply Lp.ext
  filter_upwards [weightedFourierPhaseRow_coeFn (f+g) x,weightedFourierPhaseRow_coeFn f x,
    weightedFourierPhaseRow_coeFn g x,Lp.coeFn_add f g,
    Lp.coeFn_add (weightedFourierPhaseRow f x) (weightedFourierPhaseRow g x)]
    with ξ hfg hf hg ha hrow
  simp only [hfg,hrow,Pi.add_apply,hf,hg,weightedFourierPhaseFunction,ha,map_add,add_mul]

lemma l2KernelEvaluation_phase_add {d : ℕ} (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (f g : Lp ℂ 2 (angularFrequencyMeasure d)) :
    l2KernelEvaluation μ (weightedFourierPhaseRow (f+g)) (weightedFourierPhaseRow_memLp μ (f+g))=
      l2KernelEvaluation μ (weightedFourierPhaseRow f) (weightedFourierPhaseRow_memLp μ f)+
      l2KernelEvaluation μ (weightedFourierPhaseRow g) (weightedFourierPhaseRow_memLp μ g) := by
  let F := l2KernelEvaluation μ (weightedFourierPhaseRow f) (weightedFourierPhaseRow_memLp μ f)
  let G := l2KernelEvaluation μ (weightedFourierPhaseRow g) (weightedFourierPhaseRow_memLp μ g)
  apply ContinuousLinearMap.ext
  intro u
  rw [add_apply]
  apply Lp.ext
  filter_upwards [l2KernelEvaluation_coeFn μ _ (weightedFourierPhaseRow_memLp μ (f+g)) u,
    l2KernelEvaluation_coeFn μ _ (weightedFourierPhaseRow_memLp μ f) u,
    l2KernelEvaluation_coeFn μ _ (weightedFourierPhaseRow_memLp μ g) u,Lp.coeFn_add (F u) (G u)]
    with x hfg hf hg hsum
  change _ = (F u+G u : Lp ℂ 2 μ) x
  rw [hfg,hsum]
  simp only [Pi.add_apply]
  change _=l2KernelEvaluation μ (weightedFourierPhaseRow f) (weightedFourierPhaseRow_memLp μ f) u x+
    l2KernelEvaluation μ (weightedFourierPhaseRow g) (weightedFourierPhaseRow_memLp μ g) u x
  rw [hf,hg,weightedFourierPhaseRow_add,inner_add_left]

namespace SignedPositionData
variable {d : ℕ} (r : SignedPositionData d)

lemma fourierProduct_add_left_rows (g₁ g₂ f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.fourierProduct (g₁+g₂) f=r.fourierProduct g₁ f+r.fourierProduct g₂ f := by
  simp only [fourierProduct,kernelFactorProduct,l2KernelEvaluation_phase_add,map_add,add_comp]

lemma fourierProduct_add_right_rows (g f₁ f₂ : Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.fourierProduct g (f₁+f₂)=r.fourierProduct g f₁+r.fourierProduct g f₂ := by
  simp only [fourierProduct,kernelFactorProduct,l2KernelEvaluation_phase_add,comp_add]

lemma rowProduct_add_left_rows {N : ℕ} (g₁ g₂ f : Fin N → Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.rowProduct (g₁+g₂) f=r.rowProduct g₁ f+r.rowProduct g₂ f := by
  simp only [rowProduct,Pi.add_apply,fourierProduct_add_left_rows,Finset.sum_add_distrib]

lemma rowProduct_add_right_rows {N : ℕ} (g f₁ f₂ : Fin N → Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.rowProduct g (f₁+f₂)=r.rowProduct g f₁+r.rowProduct g f₂ := by
  simp only [rowProduct,Pi.add_apply,fourierProduct_add_right_rows,Finset.sum_add_distrib]

theorem unitRowProduct_eq_zero_of_orthogonal {N : ℕ} (A B : FourierUnitRowData d N)
    (h : ∀ ξ η,⟪A.row ξ,B.row η⟫_ℂ=0) : r.unitRowProduct A B=0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [r.unitRowProduct_double_kernel]
  simp [unitRowKernel,h]

end SignedPositionData

namespace FourierUnitRowData
variable {d N : ℕ}

theorem component_error_mass_le (A A₀ : FourierUnitRowData d N) (hW : A₀.weight=A.weight)
    {ε : ℝ} (_hε : 0≤ε) (he : ∀ ξ,A.weight ξ≠0 → ‖A.row ξ-A₀.row ξ‖≤ε) :
    (∑ i,‖A.component i-A₀.component i‖^2)≤ε^2*A.mass := by
  let μ := angularFrequencyMeasure d
  let f := fun i : Fin N => A.component i-A₀.component i
  have hfi (i : Fin N) : Integrable (fun ξ => ‖f i ξ‖^2) μ :=
    (Lp.memLp (f i)).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hg : Integrable (fun ξ => (A.weight ξ)^2) μ := by
    have hh := A.weight_memLp.integrable_norm_pow (by decide : (2:ℕ)≠0)
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  have hae : ∀ᵐ ξ ∂μ,∀ i : Fin N,
      f i ξ=(A.weight ξ:ℂ)*(A.row ξ i-A₀.row ξ i) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_sub (A.component i) (A₀.component i),
      A.component_coeFn i,A₀.component_coeFn i] with ξ hs hu hv
    change ((A.component i-A₀.component i : Lp ℂ 2 μ) ξ)=_
    rw [hs]
    simp only [Pi.sub_apply,hu,hv,hW,mul_sub]
  change (∑ i,‖f i‖^2)≤_
  simp_rw [sq_norm_L2_eq_integral]
  rw [← integral_finsetSum _ (fun i _ => hfi i),mass,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hfi i)) (hg.const_mul (ε^2))
  filter_upwards [hae] with ξ hx
  simp_rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← PiLp.sub_apply]
  rw [← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2]
  by_cases hz : A.weight ξ=0
  · simp [hz]
  · have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he ξ hz) 2)
      (sq_nonneg (A.weight ξ))
    exact hh.trans_eq (mul_comm _ _)

theorem component_error_sqrt_le (A A₀ : FourierUnitRowData d N) (hW : A₀.weight=A.weight)
    {ε : ℝ} (hε : 0≤ε) (he : ∀ ξ,A.weight ξ≠0 → ‖A.row ξ-A₀.row ξ‖≤ε) :
    Real.sqrt (∑ i,‖A.component i-A₀.component i‖^2)≤ε*Real.sqrt A.mass := by
  have h := Real.sqrt_le_sqrt (A.component_error_mass_le A₀ hW hε he)
  rwa [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq hε] at h

end FourierUnitRowData

theorem SignedPositionData.unitRowProduct_traceNorm_le_of_anchors {d N : ℕ}
    (r : SignedPositionData d) (A B A₀ B₀ : FourierUnitRowData d N)
    (hA : A₀.weight=A.weight) (hB : B₀.weight=B.weight)
    {ε₁ ε₂ : ℝ} (h₁ : 0≤ε₁) (h₂ : 0≤ε₂)
    (he₁ : ∀ ξ,A.weight ξ≠0 → ‖A.row ξ-A₀.row ξ‖≤ε₁)
    (he₂ : ∀ ξ,B.weight ξ≠0 → ‖B.row ξ-B₀.row ξ‖≤ε₂)
    (horth : ∀ ξ η,⟪A₀.row ξ,B₀.row η⟫_ℂ=0) :
    extendedTraceNorm (r.unitRowProduct A B)≤
      ENNReal.ofReal ((∫ x,|r.value x|)*(ε₁+ε₂)*Real.sqrt A.mass*Real.sqrt B.mass) := by
  let E := A.component-A₀.component
  let F := B.component-B₀.component
  let L := ∫ x,|r.value x|
  have hL : 0≤L := integral_nonneg (fun _ => abs_nonneg _)
  have hA₀ : A₀.mass=A.mass := by simp only [FourierUnitRowData.mass,hA]
  have hleft : r.rowProduct A.component B.component=
      r.rowProduct E B.component+r.rowProduct A₀.component B.component := by
    rw [← r.rowProduct_add_left_rows]
    simp [E]
  have hright : r.rowProduct A₀.component B.component=
      r.rowProduct A₀.component F+r.rowProduct A₀.component B₀.component := by
    rw [← r.rowProduct_add_right_rows]
    simp [F]
  have hzero : r.rowProduct A₀.component B₀.component=0 :=
    r.unitRowProduct_eq_zero_of_orthogonal A₀ B₀ horth
  rw [SignedPositionData.unitRowProduct,hleft,hright,hzero,add_zero]
  have hus : extendedTraceNorm (r.rowProduct E B.component)≤
      ENNReal.ofReal (L*ε₁*Real.sqrt A.mass*Real.sqrt B.mass) := by
    refine (r.rowProduct_traceNorm_le E B.component).trans ?_
    rw [B.component_mass]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (A.component_error_sqrt_le A₀ hA h₁ he₁) hL) (Real.sqrt_nonneg B.mass)
    exact hh.trans_eq (by ring)
  have hvs : extendedTraceNorm (r.rowProduct A₀.component F)≤
      ENNReal.ofReal (L*ε₂*Real.sqrt A.mass*Real.sqrt B.mass) := by
    refine (r.rowProduct_traceNorm_le A₀.component F).trans ?_
    rw [A₀.component_mass,hA₀]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (B.component_error_sqrt_le B₀ hB h₂ he₂)
      (mul_nonneg hL (Real.sqrt_nonneg A.mass))
    exact hh.trans_eq (by ring)
  apply (extendedTraceNorm_add_le _ _).trans
  apply (add_le_add hus hvs).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [L]
  ring

end HighDimPolya

end
end

/-! ## Source Voronoi Cells -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Metric MeasureTheory Function
open scoped InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def sourceUnitDirection {K : ℕ} (z : Ambient K) : Ambient K :=
  ‖z‖⁻¹ • z

theorem norm_sourceUnitDirection {K : ℕ} {z : Ambient K} (hz : z≠0) :
    ‖sourceUnitDirection z‖=1 := by
  rw [sourceUnitDirection,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

structure SourceAngularNet (K : ℕ) (δ : ℝ) where
  sites : Finset (Ambient K)
  unit : ∀ x∈sites,‖x‖=1
  antipodal : ∀ x∈sites,-x ∈ sites
  cover : ∀ x : Ambient K,‖x‖=1 → ∃ a∈sites,dist x a<δ

theorem sourceAngularNet_nonempty (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (SourceAngularNet K δ) := by
  obtain ⟨s,hs,hfin,hcov⟩ := (isCompact_sphere (0:Ambient K) 1).finite_cover_balls hδ
  let A := hfin.toFinset
  let P := A ∪ A.image Neg.neg
  have hunit : ∀ a∈A,‖a‖=1 := by
    intro a ha
    have hh : a ∈ sphere (0:Ambient K) 1 := hs (hfin.mem_toFinset.mp ha)
    simpa only [mem_sphere,dist_zero_right] using hh
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hunit x hx
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      rw [norm_neg,hunit a ha]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (by simpa only [neg_neg] using ha)
  · intro x hx
    have hxs : x ∈ sphere (0:Ambient K) 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcov hxs)
    exact ⟨a,Finset.mem_union_left _ (hfin.mem_toFinset.mpr ha),hxa⟩

namespace SourceAngularNet
variable {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)

def opposite (a : ↥P.sites) : ↥P.sites := ⟨-a.1,P.antipodal a.1 a.2⟩

lemma opposite_opposite (a : ↥P.sites) : P.opposite (P.opposite a)=a := by
  apply Subtype.ext
  exact neg_neg _

def cell (a : ↥P.sites) : Set (Ambient K) :=
  {z | ∀ b∈P.sites.erase a.1,⟪z,b⟫_ℝ<⟪z,a.1⟫_ℝ}

theorem isOpen_cell (a : ↥P.sites) : IsOpen (P.cell a) := by
  convert isOpen_biInter_finset (s := P.sites.erase a.1)
    (f := fun b => {z : Ambient K | ⟪z,b⟫_ℝ<⟪z,a.1⟫_ℝ})
    (fun b _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) using 1
  ext z
  simp [cell]

theorem cell_pairwise : Pairwise (Disjoint on P.cell) := by
  intro a b hab
  have habv : a.1≠b.1 := fun h => hab (Subtype.ext h)
  apply Set.disjoint_left.mpr
  intro z ha hb
  exact (ha b.1 (Finset.mem_erase.mpr ⟨Ne.symm habv,b.2⟩)).not_gt
    (hb a.1 (Finset.mem_erase.mpr ⟨habv,a.2⟩))

theorem neg_mem_cell (a : ↥P.sites) {z : Ambient K} (hz : z ∈ P.cell a) :
    -z ∈ P.cell (P.opposite a) := by
  intro b hb
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
  have hn : -b≠a.1 := by
    intro h
    apply hne
    change b=-a.1
    rw [← h,neg_neg]
  have hh := hz (-b) (Finset.mem_erase.mpr ⟨hn,P.antipodal b hm⟩)
  change ⟪-z,b⟫_ℝ<⟪-z,-a.1⟫_ℝ
  simpa only [inner_neg_left,inner_neg_right,neg_neg] using hh

theorem neg_mem_cell_iff (a : ↥P.sites) (z : Ambient K) :
    -z ∈ P.cell (P.opposite a) ↔ z ∈ P.cell a := by
  refine ⟨?_,P.neg_mem_cell a⟩
  intro hz
  simpa only [neg_neg,P.opposite_opposite] using P.neg_mem_cell (P.opposite a) hz

theorem direction_dist_lt (a : ↥P.sites) {z : Ambient K} (hz : z≠0) (ha : z∈P.cell a) :
    dist (sourceUnitDirection z) a.1<δ := by
  let v := sourceUnitDirection z
  obtain ⟨b,hb,hclose⟩ := P.cover v (norm_sourceUnitDirection hz)
  by_cases h : b=a.1
  · simpa only [h] using hclose
  have hcompare := ha b (Finset.mem_erase.mpr ⟨h,hb⟩)
  have hnorm : 0<‖z‖ := norm_pos_iff.mpr hz
  have hv : ⟪v,b⟫_ℝ<⟪v,a.1⟫_ℝ := by
    simpa only [v,sourceUnitDirection,real_inner_smul_left] using
      mul_lt_mul_of_pos_left hcompare (inv_pos.mpr hnorm)
  have hsq : dist v a.1 ^ 2≤dist v b ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,P.unit a.1 a.2,P.unit b hb]
    linarith only [hv]
  have hsa : 0≤dist v a.1 := dist_nonneg
  have hsb : 0≤dist v b := dist_nonneg
  exact (by nlinarith only [hsq,hsa,hsb] : dist v a.1≤dist v b).trans_lt hclose

theorem direction_diameter (a : ↥P.sites) {z w : Ambient K} (hz : z≠0) (hw : w≠0)
    (ha : z∈P.cell a) (hb : w∈P.cell a) :
    dist (sourceUnitDirection z) (sourceUnitDirection w)<2*δ := by
  have h₁ := P.direction_dist_lt a hz ha
  have h₂ := P.direction_dist_lt a hw hb
  have ht := dist_triangle (sourceUnitDirection z) a.1 (sourceUnitDirection w)
  rw [dist_comm a.1 (sourceUnitDirection w)] at ht
  linarith only [h₁,h₂,ht]

def ties : Set (Ambient K) :=
  ⋃ a : ↥P.sites,⋃ b : ↥P.sites,
    if a=b then ∅ else {z | ⟪z,a.1⟫_ℝ=⟪z,b.1⟫_ℝ}

theorem volume_inner_tie {a b : Ambient K} (hab : a≠b) :
    volume {z : Ambient K | ⟪z,a⟫_ℝ=⟪z,b⟫_ℝ}=0 := by
  let v := a-b
  let L := (innerSL ℝ v).toLinearMap
  have hv : v≠0 := sub_ne_zero.mpr hab
  have hproper : L.ker≠⊤ := by
    intro he
    have hm : v∈L.ker := by rw [he]; exact Submodule.mem_top
    change ⟪v,v⟫_ℝ=0 at hm
    rw [real_inner_self_eq_norm_sq] at hm
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) hm
  have hset : {z : Ambient K | ⟪z,a⟫_ℝ=⟪z,b⟫_ℝ}=(L.ker : Set (Ambient K)) := by
    ext z
    change (⟪z,a⟫_ℝ=⟪z,b⟫_ℝ) ↔ ⟪v,z⟫_ℝ=0
    simp only [v,inner_sub_left,real_inner_comm a z,real_inner_comm b z,sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule volume L.ker hproper

theorem volume_ties : volume P.ties=0 := by
  apply measure_iUnion_null
  intro a
  apply measure_iUnion_null
  intro b
  by_cases h : a=b
  · simp [h]
  · rw [ite_eq_right h]
    exact volume_inner_tie (fun he => h (Subtype.ext he))

theorem exists_mem_cell_of_no_tie {z : Ambient K} (hz : z≠0) (ht : z∉P.ties) :
    ∃ a : ↥P.sites,z∈P.cell a := by
  obtain ⟨a,ha,_⟩ := P.cover _ (norm_sourceUnitDirection hz)
  obtain ⟨b,hb,hmax⟩ := P.sites.exists_max_image (fun c => ⟪z,c⟫_ℝ) ⟨a,ha⟩
  refine ⟨⟨b,hb⟩,?_⟩
  intro c hc
  obtain ⟨hne,hc⟩ := Finset.mem_erase.mp hc
  apply lt_of_le_of_ne (hmax c hc)
  intro he
  apply ht
  apply mem_iUnion.mpr ⟨⟨c,hc⟩,?_⟩
  apply mem_iUnion.mpr ⟨⟨b,hb⟩,?_⟩
  rw [ite_eq_right (show (⟨c,hc⟩ : ↥P.sites)≠⟨b,hb⟩ from fun h => hne (congrArg Subtype.val h))]
  exact he

theorem volume_compl_cells (hK : 0<K) :
    volume (⋃ a : ↥P.sites,P.cell a)ᶜ=0 := by
  have hdim : 0<Module.finrank ℝ (Ambient K) := by simpa [Ambient] using hK
  let : Nontrivial (Ambient K) := Module.nontrivial_of_finrank_pos hdim
  have hnull : volume (({0} : Set (Ambient K)) ∪ P.ties)=0 :=
    measure_union_null (measure_singleton 0) P.volume_ties
  refine measure_mono_null ?_ hnull
  intro z hz
  by_cases he : z=0
  · exact Or.inl he
  · apply Or.inr
    by_contra ht
    exact hz (mem_iUnion.mpr (P.exists_mem_cell_of_no_tie he ht))

end SourceAngularNet
end HighDimPolya

end
end

/-! ## Flat Partition Tree Graft -/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatCutTree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {d : ℕ}

def unbindLeaf : (T : FlatCutTree d) → (f : T.Leaf → FlatCutTree d) →
    (T.bind f).Leaf → Σ i : T.Leaf, (f i).Leaf
  | .leaf,_,j => ⟨(),j⟩
  | .branch _ high _,f,.inl j =>
    let p := high.unbindLeaf (fun i => f (.inl i)) j
    ⟨.inl p.1,p.2⟩
  | .branch _ _ low,f,.inr j =>
    let p := low.unbindLeaf (fun i => f (.inr i)) j
    ⟨.inr p.1,p.2⟩

def bindLeafEquiv (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d) :
    (Σ i : T.Leaf, (f i).Leaf) ≃ (T.bind f).Leaf where
  toFun p := T.bindLeaf f p.1 p.2
  invFun := T.unbindLeaf f
  left_inv := by
    induction T with
    | leaf => rintro ⟨⟨⟩,j⟩; rfl
    | branch a high low ihh ihl =>
      rintro ⟨i,j⟩
      cases i with
      | inl i =>
        simpa only [bindLeaf,unbindLeaf] using
          congrArg (fun p : Σ k : high.Leaf, (f (.inl k)).Leaf =>
            (⟨.inl p.1,p.2⟩ : Σ k, (f k).Leaf)) (ihh (fun k => f (.inl k)) ⟨i,j⟩)
      | inr i =>
        simpa only [bindLeaf,unbindLeaf] using
          congrArg (fun p : Σ k : low.Leaf, (f (.inr k)).Leaf =>
            (⟨.inr p.1,p.2⟩ : Σ k, (f k).Leaf)) (ihl (fun k => f (.inr k)) ⟨i,j⟩)
  right_inv := by
    induction T with
    | leaf => intro j; rfl
    | branch a high low ihh ihl =>
      intro j
      cases j with
      | inl j => exact congrArg Sum.inl (ihh (fun i => f (.inl i)) j)
      | inr j => exact congrArg Sum.inr (ihl (fun i => f (.inr i)) j)

def bindNode : (T : FlatCutTree d) → (f : T.Leaf → FlatCutTree d) →
    T.Node ⊕ (Σ i : T.Leaf, (f i).Node) → (T.bind f).Node
  | .leaf, _, .inl j => j.elim
  | .leaf, _, .inr ⟨(),j⟩ => j
  | .branch _ _ _, _, .inl (.inl j) => .inl j
  | .branch _ high _, f, .inl (.inr (.inl j)) =>
    .inr (.inl (high.bindNode (fun i => f (.inl i)) (.inl j)))
  | .branch _ _ low, f, .inl (.inr (.inr j)) =>
    .inr (.inr (low.bindNode (fun i => f (.inr i)) (.inl j)))
  | .branch _ high _, f, .inr ⟨.inl i,j⟩ =>
    .inr (.inl (high.bindNode (fun i => f (.inl i)) (.inr ⟨i,j⟩)))
  | .branch _ _ low, f, .inr ⟨.inr i,j⟩ =>
    .inr (.inr (low.bindNode (fun i => f (.inr i)) (.inr ⟨i,j⟩)))

def unbindNode : (T : FlatCutTree d) → (f : T.Leaf → FlatCutTree d) →
    (T.bind f).Node → T.Node ⊕ (Σ i : T.Leaf, (f i).Node)
  | .leaf,_,j => .inr ⟨(),j⟩
  | .branch _ _ _,_,.inl j => .inl (.inl j)
  | .branch _ high _,f,.inr (.inl j) =>
    match high.unbindNode (fun i => f (.inl i)) j with
    | .inl j => .inl (.inr (.inl j))
    | .inr ⟨i,j⟩ => .inr ⟨.inl i,j⟩
  | .branch _ _ low,f,.inr (.inr j) =>
    match low.unbindNode (fun i => f (.inr i)) j with
    | .inl j => .inl (.inr (.inr j))
    | .inr ⟨i,j⟩ => .inr ⟨.inr i,j⟩

theorem unbindNode_bindNode (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (j : T.Node ⊕ (Σ i : T.Leaf, (f i).Node)) :
    T.unbindNode f (T.bindNode f j)=j := by
  induction T with
  | leaf =>
    rcases j with j | ⟨⟨⟩,j⟩
    · exact j.elim
    · rfl
  | branch a high low ihh ihl =>
    rcases j with (j | (j | j)) | ⟨i,j⟩
    · rfl
    · simp only [bindNode,unbindNode,ihh]
    · simp only [bindNode,unbindNode,ihl]
    · cases i with
      | inl i => simp only [bindNode,unbindNode,ihh]
      | inr i => simp only [bindNode,unbindNode,ihl]

theorem bindNode_unbindNode (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (j : (T.bind f).Node) : T.bindNode f (T.unbindNode f j)=j := by
  induction T with
  | leaf => rfl
  | branch a high low ihh ihl =>
    rcases j with j | (j | j)
    · rfl
    · have he := ihh (fun i => f (.inl i)) j
      rcases h : high.unbindNode (fun i => f (.inl i)) j with k | ⟨i,k⟩ <;>
        simp only [unbindNode,h,bindNode] <;>
        exact congrArg (fun k => Sum.inr (Sum.inl k)) (by simpa only [h] using he)
    · have he := ihl (fun i => f (.inr i)) j
      rcases h : low.unbindNode (fun i => f (.inr i)) j with k | ⟨i,k⟩ <;>
        simp only [unbindNode,h,bindNode] <;>
        exact congrArg (fun k => Sum.inr (Sum.inr k)) (by simpa only [h] using he)

def bindNodeEquiv (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d) :
    (T.Node ⊕ (Σ i : T.Leaf, (f i).Node)) ≃ (T.bind f).Node where
  toFun := T.bindNode f
  invFun := T.unbindNode f
  left_inv := T.unbindNode_bindNode f
  right_inv := T.bindNode_unbindNode f

theorem bindNode_old_cuts (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d) (j : T.Node) :
    (T.bind f).nodeCuts (T.bindNode f (.inl j))=T.nodeCuts j ∧
      (T.bind f).nodeCut (T.bindNode f (.inl j))=T.nodeCut j := by
  induction T with
  | leaf => exact j.elim
  | branch a high low ihh ihl =>
    rcases j with j | (j | j)
    · exact ⟨rfl,rfl⟩
    · obtain ⟨hcuts,hcut⟩ := ihh (fun i => f (.inl i)) j
      constructor
      · simpa only [bind,bindNode,nodeCuts] using
          congrArg (List.cons ({a with high := true} : FlatPathCut d)) hcuts
      · simpa only [bind,bindNode,nodeCut] using hcut
    · obtain ⟨hcuts,hcut⟩ := ihl (fun i => f (.inr i)) j
      constructor
      · simpa only [bind,bindNode,nodeCuts] using
          congrArg (List.cons ({a with high := false} : FlatPathCut d)) hcuts
      · simpa only [bind,bindNode,nodeCut] using hcut

theorem bindNode_new_cuts (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Node) :
    (T.bind f).nodeCuts (T.bindNode f (.inr ⟨i,j⟩))=T.leafCuts i++(f i).nodeCuts j ∧
      (T.bind f).nodeCut (T.bindNode f (.inr ⟨i,j⟩))=(f i).nodeCut j := by
  induction T with
  | leaf => cases i; exact ⟨rfl,rfl⟩
  | branch a high low ihh ihl =>
    cases i with
    | inl i =>
      obtain ⟨hcuts,hcut⟩ := ihh (fun i => f (.inl i)) i j
      constructor
      · simpa only [bind,bindNode,nodeCuts,leafCuts,List.cons_append] using
          congrArg (List.cons ({a with high := true} : FlatPathCut d)) hcuts
      · simpa only [bind,bindNode,nodeCut] using hcut
    | inr i =>
      obtain ⟨hcuts,hcut⟩ := ihl (fun i => f (.inr i)) i j
      constructor
      · simpa only [bind,bindNode,nodeCuts,leafCuts,List.cons_append] using
          congrArg (List.cons ({a with high := false} : FlatPathCut d)) hcuts
      · simpa only [bind,bindNode,nodeCut] using hcut

theorem fromOne_node_weight (T : FlatCutTree d) (j : T.Node) (ξ : Ambient d) :
    T.fromOne.program.evaluate.input ξ (T.runInput .initial () j)=
      ((T.nodeCuts j).map fun a => a.factor ξ).prod*
        flatSplitHigh (T.nodeCut j).level (T.nodeCut j).width ((T.nodeCut j).coordinateFn ξ)*
        flatSplitLow (T.nodeCut j).level (T.nodeCut j).width ((T.nodeCut j).coordinateFn ξ) := by
  simpa only [fromOne,FlatSplitProgram.evaluate,FlatPartitionSystem.initial,one_mul] using
    T.runInput_weight .initial () j ξ

theorem bindLeaf_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Leaf) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.output ξ ((T.bind f).fromOne.leaves (T.bindLeaf f i j))=
      T.fromOne.program.evaluate.output ξ (T.fromOne.leaves i)*
        (f i).fromOne.program.evaluate.output ξ ((f i).fromOne.leaves j) := by
  rw [fromOne_leaf_weight,bindLeaf_cuts,List.map_append,List.prod_append,
    T.fromOne_leaf_weight,(f i).fromOne_leaf_weight]

theorem bindNode_old_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (j : T.Node) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.input ξ ((T.bind f).runInput .initial ()
      (T.bindNode f (.inl j)))=T.fromOne.program.evaluate.input ξ (T.runInput .initial () j) := by
  obtain ⟨hcuts,hcut⟩ := T.bindNode_old_cuts f j
  rw [fromOne_node_weight,fromOne_node_weight,hcuts,hcut]

theorem bindNode_new_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Node) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.input ξ ((T.bind f).runInput .initial ()
      (T.bindNode f (.inr ⟨i,j⟩)))=
      T.fromOne.program.evaluate.output ξ (T.fromOne.leaves i)*
        (f i).fromOne.program.evaluate.input ξ ((f i).runInput .initial () j) := by
  obtain ⟨hcuts,hcut⟩ := T.bindNode_new_cuts f i j
  rw [fromOne_node_weight,hcuts,hcut,List.map_append,List.prod_append,
    T.fromOne_leaf_weight,(f i).fromOne_node_weight]
  ring

def graftOutputEquiv (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d) :
    (Σ i : T.Leaf, (f i).Leaf) ≃ FlatPartitionIndex (T.bind f).fromOne.length :=
  (T.bindLeafEquiv f).trans (T.bind f).outputEquiv

def graftInputEquiv (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d) :
    (FlatPartitionIndex T.fromOne.length ⊕ (Σ i : T.Leaf, (f i).Node)) ≃
      FlatPartitionIndex (T.bind f).fromOne.length :=
  (Equiv.sumCongr (T.inputEquiv .initial ()).symm (.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (.refl _) (T.bindNodeEquiv f)).trans ((T.bind f).inputEquiv .initial ())))

theorem graftOutputEquiv_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Leaf) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.output ξ (T.graftOutputEquiv f ⟨i,j⟩)=
      T.fromOne.program.evaluate.output ξ (T.fromOne.leaves i)*
        (f i).fromOne.program.evaluate.output ξ ((f i).fromOne.leaves j) :=
  T.bindLeaf_weight f i j ξ

theorem graftInputEquiv_old_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (k : FlatPartitionIndex T.fromOne.length) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.input ξ (T.graftInputEquiv f (.inl k))=
      T.fromOne.program.evaluate.input ξ k := by
  obtain ⟨k,rfl⟩ := (T.inputEquiv .initial ()).surjective k
  have hmap : (Equiv.sumCongr (T.inputEquiv .initial ()).symm
      (Equiv.refl (Σ i : T.Leaf, (f i).Node))) (.inl (T.inputEquiv .initial () k))=.inl k := by
    change Sum.inl ((T.inputEquiv .initial ()).symm (T.inputEquiv .initial () k))=_
    rw [Equiv.symm_apply_apply]
  let F : ((FlatPartitionIndex 0 ⊕ T.Node) ⊕ (Σ i : T.Leaf, (f i).Node)) → ℝ :=
    fun j => (T.bind f).fromOne.program.evaluate.input ξ
      ((T.bind f).inputEquiv .initial ()
        ((Equiv.sumCongr (Equiv.refl _) (T.bindNodeEquiv f)) ((Equiv.sumAssoc _ _ _) j)))
  refine (congrArg F hmap).trans ?_
  cases k with
  | inl k =>
    change ((T.bind f).run .initial ()).program.evaluate.input ξ
      (((T.bind f).run .initial ()).embed k)=
        (T.run .initial ()).program.evaluate.input ξ ((T.run .initial ()).embed k)
    rw [(T.bind f).run_input_old,T.run_input_old]
  | inr j => exact T.bindNode_old_weight f j ξ

theorem graftInputEquiv_new_weight (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Node) (ξ : Ambient d) :
    (T.bind f).fromOne.program.evaluate.input ξ (T.graftInputEquiv f (.inr ⟨i,j⟩))=
      T.fromOne.program.evaluate.output ξ (T.fromOne.leaves i)*
        (f i).fromOne.program.evaluate.input ξ ((f i).runInput .initial () j) :=
  T.bindNode_new_weight f i j ξ

theorem graftOutputEquiv_depth (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Leaf) :
    (T.bind f).fromOne.program.rowDepth (T.graftOutputEquiv f ⟨i,j⟩)=
      T.fromOne.program.rowDepth (T.fromOne.leaves i)+( (f i).leafCuts j).length := by
  change (T.bind f).fromOne.program.rowDepth ((T.bind f).fromOne.leaves (T.bindLeaf f i j))=_
  rw [fromOne_leaf_depth,bindLeaf_cuts,List.length_append,T.fromOne_leaf_depth]

end HighDimPolya.FlatCutTree

end
end

/-! ## Source Mask Cut Tree -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure SourceCellMask (K : ℕ) where
  mask : Ambient K → ℝ
  smooth : ContDiff ℝ ∞ mask
  compact : HasCompactSupport mask
  bounds : ∀ z,0 ≤ mask z ∧ mask z ≤ 1

namespace SourceCellMask
variable {K d : ℕ}

def split (s : SourceCellMask K) : CompactFlatSplit K :=
  ⟨s.mask,s.smooth,s.compact,1/2,1/8,by norm_num⟩

def high (s : SourceCellMask K) (z : Ambient K) : ℝ := flatSplitHigh (1/2) (1/8) (s.mask z)

def low (s : SourceCellMask K) (z : Ambient K) : ℝ := flatSplitLow (1/2) (1/8) (s.mask z)

def overlap (s : SourceCellMask K) (z : Ambient K) : ℝ := s.high z*s.low z

lemma high_bounds (s : SourceCellMask K) (z : Ambient K) : 0 ≤ s.high z ∧ s.high z ≤ 1 :=
  flatSplitHigh_bounds _ _ _

lemma low_bounds (s : SourceCellMask K) (z : Ambient K) : 0 ≤ s.low z ∧ s.low z ≤ 1 :=
  flatSplitLow_bounds _ _ _

lemma overlap_bounds (s : SourceCellMask K) (z : Ambient K) :
    0 ≤ s.overlap z ∧ s.overlap z ≤ 1 :=
  ⟨mul_nonneg (s.high_bounds z).1 (s.low_bounds z).1,
    (mul_le_mul (s.high_bounds z).2 (s.low_bounds z).2 (s.low_bounds z).1 zero_le_one).trans_eq
      (one_mul 1)⟩

lemma high_eq_zero (s : SourceCellMask K) {z : Ambient K} (h : s.mask z=0) : s.high z=0 := by
  unfold high
  rw [h]
  exact flatSplitHigh_eq_zero (by norm_num) (by norm_num)

lemma low_eq_one (s : SourceCellMask K) {z : Ambient K} (h : s.mask z=0) : s.low z=1 := by
  unfold low
  rw [h]
  exact flatSplitLow_eq_one (by norm_num) (by norm_num)

lemma high_eq_one (s : SourceCellMask K) {z : Ambient K} (h : s.mask z=1) : s.high z=1 := by
  unfold high
  rw [h]
  exact flatSplitHigh_eq_one (by norm_num) (by norm_num)

lemma low_eq_zero (s : SourceCellMask K) {z : Ambient K} (h : s.mask z=1) : s.low z=0 := by
  unfold low
  rw [h]
  exact flatSplitLow_eq_zero (by norm_num) (by norm_num)

def DisjointFamily (ss : List (SourceCellMask K)) : Prop :=
  ss.Pairwise (fun s t => ∀ z,s.mask z=0 ∨ t.mask z=0)

def residual (ss : List (SourceCellMask K)) (z : Ambient K) : ℝ :=
  (ss.map fun s => s.low z).prod

lemma residual_bounds (ss : List (SourceCellMask K)) (z : Ambient K) :
    0 ≤ residual ss z ∧ residual ss z ≤ 1 := by
  induction ss with
  | nil => simp [residual]
  | cons s ss ih =>
    change 0 ≤ s.low z*residual ss z ∧ s.low z*residual ss z ≤ 1
    exact ⟨mul_nonneg (s.low_bounds z).1 ih.1,
      (mul_le_mul (s.low_bounds z).2 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩

def cutTree (e : Fin K → Fin d) : List (SourceCellMask K) → FlatCutTree d
  | [] => .leaf
  | s::ss => .branch (s.split.pathCut e true) .leaf (cutTree e ss)

theorem cutTree_mixed (e : Fin K → Fin d) (ss : List (SourceCellMask K)) (δ : ℝ) :
    (cutTree e ss).UsesMixedCuts e (ss.map split) δ := by
  have aux (ts : List (SourceCellMask K)) (ht : ∀ s∈ts,s ∈ ss) :
      (cutTree e ts).UsesMixedCuts e (ss.map split) δ := by
    induction ts with
    | nil => trivial
    | cons s ts ih =>
      exact ⟨Or.inr ⟨s.split,List.mem_map.mpr ⟨s,ht s List.mem_cons_self,rfl⟩,rfl,rfl,rfl⟩,
        trivial,ih (fun t h => ht t (List.mem_cons_of_mem _ h))⟩
  exact aux ss (fun _ h => h)

def optionFinHeadEquiv (n : ℕ) : Option (Fin (n+1)) ≃ Unit ⊕ Option (Fin n) where
  toFun
    | none => .inr none
    | some i => Fin.cases (.inl ()) (fun k => .inr (some k)) i
  invFun
    | .inl _ => some 0
    | .inr none => none
    | .inr (some i) => some i.succ
  left_inv := by
    intro i
    cases i with
    | none => rfl
    | some i => cases i using Fin.cases <;> simp
  right_inv := by
    rintro (⟨⟩ | (_ | i)) <;> simp

def finHeadEquiv (n : ℕ) : Fin (n+1) ≃ Unit ⊕ Fin n where
  toFun i := Fin.cases (.inl ()) (fun k => .inr k) i
  invFun
    | .inl _ => 0
    | .inr i => i.succ
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by rintro (⟨⟩ | i) <;> simp

def leafEquiv (e : Fin K → Fin d) : (ss : List (SourceCellMask K)) →
    Option (Fin ss.length) ≃ (cutTree e ss).Leaf
  | [] =>
    { toFun := fun _ => ()
      invFun := fun _ => none
      left_inv := fun i => by cases i with | none => rfl | some i => exact Fin.elim0 i
      right_inv := fun i => by cases i; rfl }
  | _::ss => (optionFinHeadEquiv ss.length).trans (Equiv.sumCongr (.refl Unit) (leafEquiv e ss))

def nodeEquiv (e : Fin K → Fin d) : (ss : List (SourceCellMask K)) →
    Fin ss.length ≃ (cutTree e ss).Node
  | [] => finZeroEquiv
  | _::ss => (finHeadEquiv ss.length).trans (Equiv.sumCongr (.refl Unit)
      ((nodeEquiv e ss).trans (Equiv.emptySum Empty (cutTree e ss).Node).symm))

def outputWeight (T : FlatCutTree d) (j : T.Leaf) (ξ : Ambient d) : ℝ :=
  T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)

def overlapWeight (T : FlatCutTree d) (j : T.Node) (ξ : Ambient d) : ℝ :=
  T.fromOne.program.evaluate.input ξ (T.runInput .initial () j)

lemma cutTree_first_output (e : Fin K → Fin d) (s : SourceCellMask K)
    (ss : List (SourceCellMask K)) (ξ : Ambient d) :
    outputWeight (cutTree e (s::ss)) (.inl ()) ξ=s.high (selectedCoordinates e ξ) := by
  unfold outputWeight
  rw [FlatCutTree.fromOne_leaf_weight]
  simp [cutTree,FlatCutTree.leafCuts,FlatPathCut.factor,split,CompactFlatSplit.pathCut,high]

lemma cutTree_later_output (e : Fin K → Fin d) (s : SourceCellMask K)
    (ss : List (SourceCellMask K)) (j : (cutTree e ss).Leaf) (ξ : Ambient d) :
    outputWeight (cutTree e (s::ss)) (.inr j) ξ=
      s.low (selectedCoordinates e ξ)*outputWeight (cutTree e ss) j ξ := by
  unfold outputWeight
  rw [FlatCutTree.fromOne_leaf_weight,(cutTree e ss).fromOne_leaf_weight]
  rfl

lemma cutTree_first_overlap (e : Fin K → Fin d) (s : SourceCellMask K)
    (ss : List (SourceCellMask K)) (ξ : Ambient d) :
    overlapWeight (cutTree e (s::ss)) (.inl ()) ξ=s.overlap (selectedCoordinates e ξ) := by
  unfold overlapWeight
  rw [FlatCutTree.fromOne_node_weight]
  simp [cutTree,FlatCutTree.nodeCuts,FlatCutTree.nodeCut,split,CompactFlatSplit.pathCut,overlap,high,low]

lemma cutTree_later_overlap (e : Fin K → Fin d) (s : SourceCellMask K)
    (ss : List (SourceCellMask K)) (j : (cutTree e ss).Node) (ξ : Ambient d) :
    overlapWeight (cutTree e (s::ss)) (.inr (.inr j)) ξ=
      s.low (selectedCoordinates e ξ)*overlapWeight (cutTree e ss) j ξ := by
  unfold overlapWeight
  rw [FlatCutTree.fromOne_node_weight,(cutTree e ss).fromOne_node_weight]
  simp only [cutTree,FlatCutTree.nodeCuts,FlatCutTree.nodeCut,List.map_cons,List.prod_cons]
  change (s.low (selectedCoordinates e ξ)*_)*_*_=_
  ring

theorem cutTree_residual (e : Fin K → Fin d) (ss : List (SourceCellMask K)) (ξ : Ambient d) :
    outputWeight (cutTree e ss) (leafEquiv e ss none) ξ=residual ss (selectedCoordinates e ξ) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change outputWeight (cutTree e (s::ss)) (.inr (leafEquiv e ss none)) ξ=_
    rw [cutTree_later_output,ih]
    rfl

theorem cutTree_cell (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (hs : DisjointFamily ss) (i : Fin ss.length) (ξ : Ambient d) :
    outputWeight (cutTree e ss) (leafEquiv e ss (some i)) ξ=
      ss[i].high (selectedCoordinates e ξ) := by
  induction ss with
  | nil => exact Fin.elim0 i
  | cons s ss ih =>
    have hpair := List.pairwise_cons.mp hs
    cases i using Fin.cases with
    | zero => exact cutTree_first_output e s ss ξ
    | succ i =>
      change outputWeight (cutTree e (s::ss)) (.inr (leafEquiv e ss (some i))) ξ=_
      rw [cutTree_later_output,ih hpair.2 i]
      change s.low (selectedCoordinates e ξ)*ss[i].high (selectedCoordinates e ξ)=
        ss[i].high (selectedCoordinates e ξ)
      rcases hpair.1 ss[i] (List.get_mem ss i) (selectedCoordinates e ξ) with h | h
      · rw [s.low_eq_one h,one_mul]
      · rw [ss[i].high_eq_zero h,mul_zero]

theorem cutTree_overlap (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (hs : DisjointFamily ss) (i : Fin ss.length) (ξ : Ambient d) :
    overlapWeight (cutTree e ss) (nodeEquiv e ss i) ξ=
      ss[i].overlap (selectedCoordinates e ξ) := by
  induction ss with
  | nil => exact Fin.elim0 i
  | cons s ss ih =>
    have hpair := List.pairwise_cons.mp hs
    cases i using Fin.cases with
    | zero => exact cutTree_first_overlap e s ss ξ
    | succ i =>
      change overlapWeight (cutTree e (s::ss)) (.inr (.inr (nodeEquiv e ss i))) ξ=_
      rw [cutTree_later_overlap,ih hpair.2 i]
      change s.low (selectedCoordinates e ξ)*ss[i].overlap (selectedCoordinates e ξ)=
        ss[i].overlap (selectedCoordinates e ξ)
      rcases hpair.1 ss[i] (List.get_mem ss i) (selectedCoordinates e ξ) with h | h
      · rw [s.low_eq_one h,one_mul]
      · simp only [overlap,ss[i].high_eq_zero h,zero_mul,mul_zero]

theorem sum_fourth_le_one (ss : List (SourceCellMask K)) (hs : DisjointFamily ss)
    (z : Ambient K) (f : SourceCellMask K → ℝ)
    (hf : ∀ s,0 ≤ f s ∧ f s ≤ 1) (hz : ∀ s,s.mask z=0 → f s=0) :
    (∑ i : Fin ss.length,(f ss[i])^4)≤1 := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have hp := List.pairwise_cons.mp hs
    change (∑ i : Fin (ss.length+1),(f ((s::ss).get i))^4)≤1
    rw [Fin.sum_univ_succ]
    change (f s)^4+(∑ i : Fin ss.length,(f ss[i])^4)≤1
    by_cases h : s.mask z=0
    · simpa only [hz s h,zero_pow (show (4:ℕ)≠0 by decide),zero_add] using ih hp.2
    · have htail (i : Fin ss.length) : f ss[i]=0 :=
        hz _ ((hp.1 _ (List.get_mem ss i) z).resolve_left h)
      simp only [htail,zero_pow (show (4:ℕ)≠0 by decide),Finset.sum_const_zero,add_zero]
      exact (pow_le_pow_left₀ (hf s).1 (hf s).2 4).trans_eq (one_pow 4)

theorem cutTree_output_fourth (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (hs : DisjointFamily ss) (ξ : Ambient d) :
    (∑ j : (cutTree e ss).Leaf,(outputWeight (cutTree e ss) j ξ)^4)≤2 := by
  rw [← (leafEquiv e ss).sum_comp (fun j => (outputWeight (cutTree e ss) j ξ)^4),Fintype.sum_option]
  simp only [cutTree_residual,cutTree_cell e ss hs]
  have h₁ := sum_fourth_le_one ss hs (selectedCoordinates e ξ) (fun s => s.high (selectedCoordinates e ξ))
    (fun s => s.high_bounds _) (fun s => s.high_eq_zero)
  have h₂ := pow_le_pow_left₀ (residual_bounds ss (selectedCoordinates e ξ)).1
    (residual_bounds ss (selectedCoordinates e ξ)).2 4
  norm_num at h₂
  linarith

theorem cutTree_overlap_fourth (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (hs : DisjointFamily ss) (ξ : Ambient d) :
    (∑ j : (cutTree e ss).Node,(overlapWeight (cutTree e ss) j ξ)^4)≤1 := by
  rw [← (nodeEquiv e ss).sum_comp (fun j => (overlapWeight (cutTree e ss) j ξ)^4)]
  simp only [cutTree_overlap e ss hs]
  exact sum_fourth_le_one ss hs (selectedCoordinates e ξ) (fun s => s.overlap (selectedCoordinates e ξ))
    (fun s => s.overlap_bounds _) (fun s h => by simp [overlap,s.high_eq_zero h])

end SourceCellMask
end HighDimPolya

end
end

/-! ## Source Conical Masks -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Metric MeasureTheory Function
open scoped Classical ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

inductive SourceRadialBand where
  | inner
  | principal
  | outer
  deriving DecidableEq, Fintype

def SourceRadialBand.region {K : ℕ} (l h : ℝ) : SourceRadialBand → Set (Ambient K)
  | .inner => (fun z : Ambient K => ‖z‖) ⁻¹' Ioo 0 l
  | .principal => (fun z : Ambient K => ‖z‖) ⁻¹' Ioo l h
  | .outer => (fun z : Ambient K => ‖z‖) ⁻¹' Ioi h

lemma SourceRadialBand.isOpen_region {K : ℕ} (l h : ℝ) (r : SourceRadialBand) :
    IsOpen (r.region l h : Set (Ambient K)) := by
  cases r
  · exact isOpen_Ioo.preimage continuous_norm
  · exact isOpen_Ioo.preimage continuous_norm
  · exact isOpen_Ioi.preimage continuous_norm

lemma SourceRadialBand.region_pairwise {K : ℕ} {l h : ℝ} (hlh : l<h) :
    Pairwise (Disjoint on fun r : SourceRadialBand => (r.region l h : Set (Ambient K))) := by
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro z hr hs
  cases r <;> cases s <;>
    simp only [SourceRadialBand.region,mem_preimage,mem_Ioo,mem_Ioi,ne_eq] at hrs hr hs <;>
    first | exact hrs trivial | linarith

namespace SourceAngularNet
variable {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)

def conical (l h : ℝ) (i : ↥P.sites × SourceRadialBand) : Set (Ambient K) :=
  P.cell i.1 ∩ i.2.region l h

lemma isOpen_conical (l h : ℝ) (i : ↥P.sites × SourceRadialBand) :
    IsOpen (P.conical l h i) :=
  (P.isOpen_cell i.1).inter (i.2.isOpen_region l h)

lemma conical_pairwise {l h : ℝ} (hlh : l<h) : Pairwise (Disjoint on P.conical l h) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  by_cases hsite : i.1=j.1
  · have hband : i.2≠j.2 := fun hh => hij (Prod.ext hsite hh)
    exact Set.disjoint_left.mp (SourceRadialBand.region_pairwise hlh hband) hi.2 hj.2
  · exact Set.disjoint_left.mp (P.cell_pairwise hsite) hi.1 hj.1

lemma volume_compl_conical (hK : 0<K) {l h : ℝ} (_hl : 0<l) (_hlh : l<h) :
    volume (⋃ i : ↥P.sites × SourceRadialBand,P.conical l h i)ᶜ=0 := by
  have hdim : 0<Module.finrank ℝ (Ambient K) := by simpa [Ambient] using hK
  let : Nontrivial (Ambient K) := Module.nontrivial_of_finrank_pos hdim
  have hzero (r : ℝ) : volume (sphere (0 : Ambient K) r)=0 :=
    Measure.addHaar_sphere volume _ _
  have hnull : volume (((⋃ a : ↥P.sites,P.cell a)ᶜ) ∪
      (sphere (0 : Ambient K) 0 ∪ sphere 0 l ∪ sphere 0 h))=0 :=
    measure_union_null (P.volume_compl_cells hK)
      (measure_union_null (measure_union_null (hzero 0) (hzero l)) (hzero h))
  apply measure_mono_null _ hnull
  intro z hz
  by_cases ha : z∈⋃ a : ↥P.sites,P.cell a
  · obtain ⟨a,ha⟩ := mem_iUnion.mp ha
    by_cases hz0 : ‖z‖=0
    · exact Or.inr (Or.inl (Or.inl (by simpa only [mem_sphere,dist_zero_right] using hz0)))
    by_cases hzl : ‖z‖=l
    · exact Or.inr (Or.inl (Or.inr (by simpa only [mem_sphere,dist_zero_right] using hzl)))
    by_cases hzh : ‖z‖=h
    · exact Or.inr (Or.inr (by simpa only [mem_sphere,dist_zero_right] using hzh))
    exfalso
    apply hz
    rcases lt_or_gt_of_ne hzl with hn | hn
    · exact mem_iUnion.mpr ⟨(a,.inner),ha,lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0),hn⟩
    · rcases lt_or_gt_of_ne hzh with hm | hm
      · exact mem_iUnion.mpr ⟨(a,.principal),ha,hn,hm⟩
      · exact mem_iUnion.mpr ⟨(a,.outer),ha,hm⟩
  · exact Or.inl ha

theorem neg_mem_conical_iff (l h : ℝ) (i : ↥P.sites × SourceRadialBand) (z : Ambient K) :
    -z∈P.conical l h (P.opposite i.1,i.2) ↔ z∈P.conical l h i := by
  have hrad : -z∈i.2.region l h ↔ z∈i.2.region l h := by
    cases i.2 <;> simp only [SourceRadialBand.region,mem_preimage,norm_neg]
  exact and_congr (P.neg_mem_cell_iff i.1 z) hrad

end SourceAngularNet

def sourceRetainedGaussian (K : ℕ) : Measure (Ambient K) :=
  volume.withDensity (fun z => ENNReal.ofReal (freeHeatKernel K (1/4) z))

theorem sourceRetainedGaussian_density (K : ℕ) :
    sourceRetainedGaussian K=volume.withDensity
      (fun z : Ambient K => ENNReal.ofReal (Real.pi^(-(K:ℝ)/2)*Real.exp (-‖z‖^2))) := by
  simp only [sourceRetainedGaussian,freeHeatKernel_quarter]

instance sourceRetainedGaussian_probability (K : ℕ) : IsProbabilityMeasure (sourceRetainedGaussian K) where
  measure_univ := by
    rw [sourceRetainedGaussian,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_freeHeatKernel K (by norm_num))
        (ae_of_all _ fun z => (freeHeatKernel_pos K (by norm_num : (0:ℝ)<1/4) z).le),
      integral_freeHeatKernel K (by norm_num),ENNReal.ofReal_one]

lemma sourceRetainedGaussian_ac (K : ℕ) :
    sourceRetainedGaussian K ≪ (volume : Measure (Ambient K)) :=
  withDensity_absolutelyContinuous _ _

namespace SourceCellMask
variable {K : ℕ}

def familyList {ι : Type*} [Fintype ι] (m : ι → SourceCellMask K) : List (SourceCellMask K) :=
  List.ofFn (fun i => m ((Fintype.equivFin ι).symm i))

theorem familyList_disjoint {ι : Type*} [Fintype ι] (m : ι → SourceCellMask K)
    (C : ι → Set (Ambient K)) (hpair : Pairwise (Disjoint on C))
    (hsupport : ∀ i,tsupport (m i).mask⊆C i) :
    DisjointFamily (familyList m) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij z
  by_cases hl : (m ((Fintype.equivFin ι).symm i)).mask z=0
  · exact Or.inl hl
  · refine Or.inr ?_
    by_contra hr
    have hne := (Fintype.equivFin ι).symm.injective.ne hij.ne
    exact Set.disjoint_left.mp (hpair hne)
      (hsupport _ (subset_tsupport _ hl)) (hsupport _ (subset_tsupport _ hr))

def exceptionalSet (ss : List (SourceCellMask K)) : Set (Ambient K) :=
  {z | (∃ s∈ss,0<s.mask z ∧ s.mask z<1) ∨ residual ss z≠0}

theorem exceptionalSet_subset_compl_cores {ι : Type*} [Fintype ι]
    (m : ι → SourceCellMask K) (C : ι → Set (Ambient K)) (hpair : Pairwise (Disjoint on C))
    (hsupport : ∀ i,tsupport (m i).mask⊆C i) :
    exceptionalSet (familyList m) ⊆ (⋃ i,{z | (m i).mask z=1})ᶜ := by
  intro z hz hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  change (m i).mask z=1 at hi
  have hci : z∈C i := hsupport i (subset_tsupport _ (by
    change (m i).mask z≠0
    rw [hi]
    exact one_ne_zero))
  rcases hz with ⟨s,hs,hpos,hlt⟩ | hres
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    let k := (Fintype.equivFin ι).symm j
    change 0<(m k).mask z at hpos
    change (m k).mask z<1 at hlt
    by_cases hk : k=i
    · rw [hk,hi] at hlt
      exact lt_irrefl _ hlt
    · exact Set.disjoint_left.mp (hpair hk) (hsupport k (subset_tsupport _ hpos.ne')) hci
  · apply hres
    have hi' : m i∈familyList m := List.mem_ofFn.mpr
      ⟨(Fintype.equivFin ι) i,congrArg m ((Fintype.equivFin ι).symm_apply_apply i)⟩
    exact List.prod_eq_zero (List.mem_map.mpr ⟨m i,hi',(m i).low_eq_zero hi⟩)

theorem exists_masks_on_open_cells {ι : Type*} [Fintype ι] (C : ι → Set (Ambient K))
    (μ : Measure (Ambient K)) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (hopen : ∀ i,IsOpen (C i)) (hcover : μ (⋃ i,C i)ᶜ=0) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ m : ι → SourceCellMask K,(∀ i,tsupport (m i).mask⊆C i) ∧
      μ (⋃ i,{z | (m i).mask z=1})ᶜ<ENNReal.ofReal ζ := by
  let ε := ζ/((Fintype.card ι:ℝ)+1)
  have hε : 0<ε := div_pos hζ (by positivity)
  have hsmall (i : ι) :=
    (hopen i).measurableSet.exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top μ (C i))
      (ENNReal.ofReal_pos.mpr hε).ne'
  choose F hsub hcompact hmeasure using hsmall
  have hmask (i : ι) :
      ∃ m : SourceCellMask K,tsupport m.mask⊆C i ∧ F i ⊆ {z | m.mask z=1} := by
    obtain ⟨V,hV,hFV,hVC,hVcompact⟩ :=
      exists_open_between_and_isCompact_closure (hcompact i) (hopen i) (hsub i)
    obtain ⟨g,hg,hr,hs,hcore⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV (hcompact i).isClosed hFV
    have hcl : tsupport g=closure V := by rw [tsupport,hs]
    refine ⟨⟨g,hg,?_,fun z => hr (mem_range_self z)⟩,?_,?_⟩
    · change IsCompact (tsupport g)
      rw [hcl]
      exact hVcompact
    · rwa [hcl]
    · exact fun z hz => (hcore z).mp hz
  choose m hmsupport hmcore using hmask
  refine ⟨m,hmsupport,?_⟩
  have hle : (⋃ i,{z | (m i).mask z=1})ᶜ ⊆ (⋃ i,C i)ᶜ ∪ ⋃ i,C i\F i := by
    intro z hz
    by_cases hc : z∈⋃ i,C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      exact Or.inr (mem_iUnion.mpr ⟨i,hi,fun hF => hz (mem_iUnion.mpr ⟨i,hmcore i hF⟩)⟩)
    · exact Or.inl hc
  have hcard : (Fintype.card ι:ℝ)*ε<ζ := by
    have he : ε*((Fintype.card ι:ℝ)+1)=ζ := by
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hε]
  calc
    _ ≤ μ ((⋃ i,C i)ᶜ ∪ ⋃ i,C i\F i) := measure_mono hle
    _ ≤ μ (⋃ i,C i)ᶜ+μ (⋃ i,C i\F i) := measure_union_le _ _
    _ ≤ ∑' i,μ (C i\F i) := by rw [hcover,zero_add]; exact measure_iUnion_le _
    _ ≤ ∑' _ : ι,ENNReal.ofReal ε := tsum_le_tsum fun i => (hmeasure i).le
    _ = ENNReal.ofReal ((Fintype.card ι:ℝ)*ε) := by
      rw [ENNReal.ofReal_mul (by positivity : 0≤(Fintype.card ι:ℝ))]
      simp [tsum_fintype,nsmul_eq_mul]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff hζ).mpr hcard

end SourceCellMask

theorem exists_sourceVoronoiMasks {K : ℕ} (hK : 0<K) {R τ ζ : ℝ}
    (hR : 0<R) (hτ : 0<τ) (hτ' : τ<1) (hζ : 0<ζ) :
    ∃ P : SourceAngularNet K (τ/2),∃ m : (↥P.sites × SourceRadialBand) → SourceCellMask K,
      (∀ i,tsupport (m i).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) i) ∧
      SourceCellMask.DisjointFamily (SourceCellMask.familyList m) ∧
      sourceRetainedGaussian K (⋃ i,{z | (m i).mask z=1})ᶜ<ENNReal.ofReal ζ ∧
      sourceRetainedGaussian K (SourceCellMask.exceptionalSet (SourceCellMask.familyList m))<
        ENNReal.ofReal ζ := by
  obtain ⟨P⟩ := sourceAngularNet_nonempty K (half_pos hτ)
  have hl : 0<(1-τ)*R := mul_pos (sub_pos.mpr hτ') hR
  have hlh : (1-τ)*R<(1+τ)*R := by nlinarith only [mul_pos hτ hR]
  let C := P.conical ((1-τ)*R) ((1+τ)*R)
  have hcover : sourceRetainedGaussian K (⋃ i,C i)ᶜ=0 :=
    (sourceRetainedGaussian_ac K) (P.volume_compl_conical hK hl hlh)
  obtain ⟨m,hms,hmc⟩ := SourceCellMask.exists_masks_on_open_cells C _ (P.isOpen_conical _ _) hcover hζ
  refine ⟨P,m,hms,SourceCellMask.familyList_disjoint m C (P.conical_pairwise hlh) hms,hmc,?_⟩
  exact (measure_mono (SourceCellMask.exceptionalSet_subset_compl_cores m C
    (P.conical_pairwise hlh) hms)).trans_lt hmc

end HighDimPolya

end
end

/-! ## Source Principal Anchors -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Real InnerProductSpace ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma gradientLiftDirection_on_selectedCoordinates {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    gradientLiftDirection R e ξ=
      gradientLiftDirection R (id : Fin K → Fin K) (selectedCoordinates e ξ) := by
  have hs (j : Fin K) :
      ⟪selectedCoordinates e ξ,coordinate (id j)⟫_ℝ=⟪ξ,coordinate (e j)⟫_ℝ := by
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,
      star_trivial,id_eq]
    rfl
  have hw : gradientLiftWeight R e ξ=
      gradientLiftWeight R (id : Fin K → Fin K) (selectedCoordinates e ξ) := by
    simp only [gradientLiftWeight,hs]
  have hc : gradientLiftCoordinates R e ξ=
      gradientLiftCoordinates R (id : Fin K → Fin K) (selectedCoordinates e ξ) := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [gradientLiftCoordinates_zero]
    · simp only [gradientLiftCoordinates_succ,hs]
  rw [gradientLiftDirection,gradientLiftDirection,hw,hc]

lemma gradientLiftWeight_id_norm {K : ℕ} (R : ℝ) (z : Ambient K) :
    gradientLiftWeight R (id : Fin K → Fin K) z=1/2+‖z‖^2/(2*R^2) := by
  rw [gradientLiftWeight,EuclideanSpace.real_norm_sq_eq]
  simp only [coordinate,id_eq,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]

def principalLiftAnchor {K : ℕ} (R : ℝ) (a : Ambient K) :
    PiLp 2 (fun _ : Fin (K+1) => ℂ) :=
  gradientLiftDirection R (id : Fin K → Fin K) (R • a)

lemma principalLiftAnchor_norm_sq {K : ℕ} (R : ℝ) (hR : R≠0) (a : Ambient K) :
    ‖principalLiftAnchor R a‖^2=1 :=
  gradientLiftDirection_norm_sq R hR (id : Fin K → Fin K) (R • a)

theorem principalLiftAnchor_antipodal_inner {K : ℕ} {R : ℝ} (hR : 0<R)
    {a : Ambient K} (ha : ‖a‖=1) :
    ⟪principalLiftAnchor R a,principalLiftAnchor R (-a)⟫_ℂ=0 := by
  have hc (v : Ambient K) (hv : ‖v‖=1) :
      principalLiftAnchor R v=gradientLiftCoordinates R (id : Fin K → Fin K) (R • v) := by
    have hw : gradientLiftWeight R (id : Fin K → Fin K) (R • v)=1 := by
      rw [gradientLiftWeight_id_norm,norm_smul,Real.norm_of_nonneg hR.le,hv,mul_one]
      field_simp [hR.ne']
      ring
    simp [principalLiftAnchor,gradientLiftDirection,hw]
  have hsq : ‖principalLiftAnchor R a-principalLiftAnchor R (-a)‖^2=2 := by
    rw [hc a ha,hc (-a) (by rw [norm_neg,ha]),gradientLiftCoordinates_sub_norm_sq]
    simp only [id_eq,coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,
      star_trivial]
    rw [← EuclideanSpace.real_norm_sq_eq,smul_neg,sub_neg_eq_add,← add_smul,norm_smul,
      Real.norm_of_nonneg (show 0≤R+R by positivity),ha,mul_one]
    field_simp [hR.ne']
    ring
  have h := gradientLiftDirection_kernel_coefficient R hR.ne' (id : Fin K → Fin K) (R • a) (R • (-a))
  change (∑ k : Fin (K+1),conj (principalLiftAnchor R a k)*principalLiftAnchor R (-a) k)-1=
    ((-‖principalLiftAnchor R a-principalLiftAnchor R (-a)‖^2/2:ℝ):ℂ) at h
  rw [hsq] at h
  norm_num at h
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  linear_combination h

theorem SourceAngularNet.principal_distance_to_site {K : ℕ} {τ R : ℝ}
    (P : SourceAngularNet K (τ/2)) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (a : ↥P.sites) {z : Ambient K} (hz : z∈P.conical ((1-τ)*R) ((1+τ)*R) (a,.principal)) :
    ‖z-R • (a:Ambient K)‖≤2*τ*R := by
  have hzcell : z∈P.cell a := hz.1
  have hzrate : (1-τ)*R<‖z‖ ∧ ‖z‖<(1+τ)*R := hz.2
  have hn : 0<‖z‖ := (mul_pos (sub_pos.mpr hτ') hR).trans hzrate.1
  let q := sourceUnitDirection z
  have hq : ‖q-(a:Ambient K)‖≤τ/2 := by
    simpa only [q,dist_eq_norm] using (P.direction_dist_lt a (norm_pos_iff.mp hn) hzcell).le
  have hrad : |‖z‖-R|≤τ*R := abs_le.mpr ⟨by linarith only [hzrate.1],by linarith only [hzrate.2]⟩
  have hsplit : z-R • (a:Ambient K)=
      ‖z‖ • (q-(a:Ambient K))+(‖z‖-R) • (a:Ambient K) := by
    rw [smul_sub,sub_smul]
    have hq' : ‖z‖ • q=z := by
      dsimp only [q]
      rw [sourceUnitDirection,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    rw [hq']
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_eq_abs,P.unit a.1 a.2,mul_one]
  have hh := mul_le_mul hzrate.2.le hq (norm_nonneg _) (by positivity : 0≤(1+τ)*R)
  apply (add_le_add hh hrad).trans
  nlinarith only [mul_nonneg (sub_nonneg.mpr hτ'.le) (mul_nonneg hτ.le hR.le)]

theorem SourceAngularNet.principal_liftAnchor_error {d K : ℕ} {τ R : ℝ}
    (P : SourceAngularNet K (τ/2)) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (a : ↥P.sites) (e : Fin K → Fin d) {ξ : Ambient d}
    (hξ : selectedCoordinates e ξ∈P.conical ((1-τ)*R) ((1+τ)*R) (a,.principal)) :
    ‖gradientLiftDirection R e ξ-principalLiftAnchor R a.1‖≤2*τ := by
  have hgeom := P.principal_distance_to_site hτ hτ' hR a hξ
  have hlift := gradientLiftDirection_sub_norm_sq_le R hR.ne' (id : Fin K → Fin K)
    Function.injective_id (selectedCoordinates e ξ) (R • (a:Ambient K))
  rw [gradientLiftDirection_on_selectedCoordinates]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine hlift.trans ?_
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have hh := pow_le_pow_left₀ (norm_nonneg _) hgeom 2
  convert hh using 1; ring

end HighDimPolya

end
end

/-! ## Flat Partition Anchored Rough -/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatPartitionSystem
open MeasureTheory
open scoped Real ENNReal InnerProductSpace ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)

def scalarLiftRow (reference : Bool) (i : ι) (ξ : Ambient d) (j : ι) : ℝ :=
  if reference then (if j=i then 1 else 0) else S.rotation ξ i j

lemma scalarLiftRow_sq_sum (reference : Bool) (i : ι) (ξ : Ambient d) :
    (∑ j,(S.scalarLiftRow reference i ξ j)^2)=1 := by
  cases reference
  · simpa only [scalarLiftRow,Bool.false_eq_true,ite_false,pow_two,ite_true] using S.row_dot ξ i i
  · simp [scalarLiftRow,ite_pow]

lemma scalarLiftRow_measurable (reference : Bool) (i j : ι) :
    Measurable (fun ξ => S.scalarLiftRow reference i ξ j) := by
  cases reference
  · simpa only [scalarLiftRow,Bool.false_eq_true,ite_false] using S.rotation_measurable i j
  · simpa only [scalarLiftRow,ite_true] using (measurable_const (a := if j=i then (1:ℝ) else 0))

def packLiftRow (reference : Bool) (i : ι) (ξ : Ambient d)
    (v : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    PiLp 2 (fun _ : Fin (Fintype.card (ι × Fin (K+1))) => ℂ) :=
  WithLp.toLp 2 fun k =>
    (S.scalarLiftRow reference i ξ ((Fintype.equivFin (ι × Fin (K+1))).symm k).1:ℂ)*
      v ((Fintype.equivFin (ι × Fin (K+1))).symm k).2

theorem packLiftRow_inner (reference : Bool) (i j : ι) (ξ η : Ambient d)
    (v w : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    ⟪S.packLiftRow reference i ξ v,S.packLiftRow reference j η w⟫_ℂ=
      ((∑ k,S.scalarLiftRow reference i ξ k*S.scalarLiftRow reference j η k:ℝ):ℂ)*
        ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply,packLiftRow,RCLike.inner_apply',
    map_mul,Complex.conj_ofReal]
  rw [(Fintype.equivFin (ι × Fin (K+1))).symm.sum_comp
    (fun p : ι × Fin (K+1) =>
      (S.scalarLiftRow reference i ξ p.1:ℂ)*conj (v p.2)*
        ((S.scalarLiftRow reference j η p.1:ℂ)*w p.2))]
  rw [Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma packLiftRow_norm (reference : Bool) (i : ι) (ξ : Ambient d)
    (v : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    ‖S.packLiftRow reference i ξ v‖=‖v‖ := by
  have h := S.packLiftRow_inner reference i i ξ ξ v v
  simp_rw [← pow_two] at h
  rw [S.scalarLiftRow_sq_sum,Complex.ofReal_one,one_mul,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,← RCLike.ofReal_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

lemma packLiftRow_sub (reference : Bool) (i : ι) (ξ : Ambient d)
    (v w : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    S.packLiftRow reference i ξ (v-w)=S.packLiftRow reference i ξ v-S.packLiftRow reference i ξ w := by
  apply PiLp.ext
  intro k
  simp only [PiLp.sub_apply,packLiftRow,PiLp.toLp_apply,mul_sub]

lemma packLiftRow_measurable (reference : Bool) (i : ι) (v : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    Measurable (fun ξ => S.packLiftRow reference i ξ v) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro k
  exact (Complex.continuous_ofReal.measurable.comp (S.scalarLiftRow_measurable reference i _)).mul
    measurable_const

def liftedFourierRowBy (reference : Bool) (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i : ι) :
    FourierUnitRowData d (Fintype.card (ι × Fin (K+1))) :=
  if reference then S.referenceFourierRow b hb R hR e i else S.fourierRow b hb R hR e i

lemma liftedFourierRowBy_weight (reference : Bool) (b : Ambient d → ℝ)
    (hb : MemLp b 2 (angularFrequencyMeasure d)) (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i : ι) :
    (S.liftedFourierRowBy reference b hb R hR e i).weight=fun ξ => b ξ*S.output ξ i := by
  cases reference <;> rfl

lemma liftedFourierRowBy_row (reference : Bool) (b : Ambient d → ℝ)
    (hb : MemLp b 2 (angularFrequencyMeasure d)) (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (i : ι) (ξ : Ambient d) :
    (S.liftedFourierRowBy reference b hb R hR e i).row ξ=
      S.packLiftRow reference i ξ (gradientLiftDirection R e ξ) := by
  cases reference
  · rfl
  · apply PiLp.ext
    intro k
    simp only [liftedFourierRowBy,ite_true,referenceFourierRow,referenceTensorRow,packLiftRow,
      scalarLiftRow,PiLp.toLp_apply]
    split <;> simp

def anchoredLiftRow (reference : Bool) (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (i : ι) (v : PiLp 2 (fun _ : Fin (K+1) => ℂ)) (hv : ‖v‖^2=1) :
    FourierUnitRowData d (Fintype.card (ι × Fin (K+1))) where
  weight := fun ξ => b ξ*S.output ξ i
  weight_memLp := S.weighted_output_memLp b hb i
  row := fun ξ => S.packLiftRow reference i ξ v
  row_measurable := S.packLiftRow_measurable reference i v
  row_norm_sq := fun ξ => by rw [S.packLiftRow_norm,hv]

theorem roughBlock_traceNorm_le_of_orthogonalAnchors {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι)
    (v w : PiLp 2 (fun _ : Fin (K+1) => ℂ)) (hv : ‖v‖^2=1) (hw : ‖w‖^2=1)
    (hvw : ⟪v,w⟫_ℂ=0)
    {ε₁ ε₂ : ℝ} (h₁ : 0≤ε₁) (h₂ : 0≤ε₂)
    (hi : ∀ ξ,S.output ξ i≠0 → ‖gradientLiftDirection R e ξ-v‖≤ε₁)
    (hj : ∀ ξ,S.output ξ j≠0 → ‖gradientLiftDirection R e ξ-w‖≤ε₂) :
    let A := ∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d
    let B := ∫ ξ,(b ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d
    extendedTraceNorm (S.roughBlock hs hf b hb R hR e i j)≤
      ENNReal.ofReal (2*(∫ x,|roughHeatPosition Ω x|)*(ε₁+ε₂)*Real.sqrt A*Real.sqrt B) := by
  dsimp only
  let r := actualRoughPositionData hs hf
  let A := ∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d
  let B := ∫ ξ,(b ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d
  let L := ∫ x,|roughHeatPosition Ω x|
  have hL : 0≤L := integral_nonneg (fun _ => abs_nonneg _)
  have hrow (ref : Bool) :
      extendedTraceNorm (r.unitRowProduct (S.liftedFourierRowBy ref b hb R hR e i)
        (S.liftedFourierRowBy ref b hb R hR e j))≤
          ENNReal.ofReal (L*(ε₁+ε₂)*Real.sqrt A*Real.sqrt B) := by
    let U := S.liftedFourierRowBy ref b hb R hR e i
    let V := S.liftedFourierRowBy ref b hb R hR e j
    let U₀ := S.anchoredLiftRow ref b hb i v hv
    let V₀ := S.anchoredLiftRow ref b hb j w hw
    have hU : U₀.weight=U.weight := (S.liftedFourierRowBy_weight ref b hb R hR e i).symm
    have hV : V₀.weight=V.weight := (S.liftedFourierRowBy_weight ref b hb R hR e j).symm
    have hmassU : U.mass=A := by simp only [U,FourierUnitRowData.mass,liftedFourierRowBy_weight,A]
    have hmassV : V.mass=B := by simp only [V,FourierUnitRowData.mass,liftedFourierRowBy_weight,B]
    have heU (ξ : Ambient d) (hξ : U.weight ξ≠0) : ‖U.row ξ-U₀.row ξ‖≤ε₁ := by
      have ho : S.output ξ i≠0 := fun hh => hξ (by simp [U,liftedFourierRowBy_weight,hh])
      change ‖(S.liftedFourierRowBy ref b hb R hR e i).row ξ-S.packLiftRow ref i ξ v‖≤ε₁
      rw [S.liftedFourierRowBy_row,← S.packLiftRow_sub,S.packLiftRow_norm]
      exact hi ξ ho
    have heV (ξ : Ambient d) (hξ : V.weight ξ≠0) : ‖V.row ξ-V₀.row ξ‖≤ε₂ := by
      have ho : S.output ξ j≠0 := fun hh => hξ (by simp [V,liftedFourierRowBy_weight,hh])
      change ‖(S.liftedFourierRowBy ref b hb R hR e j).row ξ-S.packLiftRow ref j ξ w‖≤ε₂
      rw [S.liftedFourierRowBy_row,← S.packLiftRow_sub,S.packLiftRow_norm]
      exact hj ξ ho
    have horth (ξ η : Ambient d) : ⟪U₀.row ξ,V₀.row η⟫_ℂ=0 := by
      change ⟪S.packLiftRow ref i ξ v,S.packLiftRow ref j η w⟫_ℂ=0
      rw [S.packLiftRow_inner,hvw,mul_zero]
    have hh := r.unitRowProduct_traceNorm_le_of_anchors U V U₀ V₀ hU hV h₁ h₂ heU heV horth
    rw [hmassU,hmassV] at hh
    exact hh
  change extendedTraceNorm (r.unitRowProduct (S.liftedFourierRowBy false b hb R hR e i)
    (S.liftedFourierRowBy false b hb R hR e j)-
      r.unitRowProduct (S.liftedFourierRowBy true b hb R hR e i)
        (S.liftedFourierRowBy true b hb R hR e j))≤_
  apply (extendedTraceNorm_sub_le _ _).trans
  apply (add_le_add (hrow false) (hrow true)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [L,A,B]
  ring

theorem roughBlock_traceNorm_le_oppositePrincipal (hd : 0<d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    {τ R : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (e : Fin K → Fin d) (i j : ι)
    (P : SourceAngularNet K (τ/2)) (a : ↥P.sites)
    (hi : ∀ ξ,S.output ξ i≠0 →
      selectedCoordinates e ξ∈P.conical ((1-τ)*R) ((1+τ)*R) (a,.principal))
    (hj : ∀ ξ,S.output ξ j≠0 →
      selectedCoordinates e ξ∈P.conical ((1-τ)*R) ((1+τ)*R) (P.opposite a,.principal)) :
    extendedTraceNorm (S.roughBlock hs hf b hb R hR.ne' e i j)≤
      ENNReal.ofReal ((64*τ*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt (∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d)*
        Real.sqrt (∫ ξ,(b ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d)) := by
  let v := principalLiftAnchor R a.1
  let w := principalLiftAnchor R (P.opposite a).1
  have hv := principalLiftAnchor_norm_sq R hR.ne' a.1
  have hw := principalLiftAnchor_norm_sq R hR.ne' (P.opposite a).1
  have horth : ⟪v,w⟫_ℂ=0 := principalLiftAnchor_antipodal_inner hR (P.unit a.1 a.2)
  refine (S.roughBlock_traceNorm_le_of_orthogonalAnchors hs hf b hb R hR.ne' e i j v w hv hw horth
    (ε₁ := 2*τ) (ε₂ := 2*τ) (by positivity) (by positivity)
    (fun ξ hx => P.principal_liftAnchor_error hτ hτ' hR a e (hi ξ hx))
    (fun ξ hx => P.principal_liftAnchor_error hτ hτ' hR (P.opposite a) e (hj ξ hx))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hL := roughHeatPosition_L1_le hd hs hp hf
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (show 0≤2*τ+2*τ by positivity))
        (by norm_num : (0:ℝ)≤2))
      (Real.sqrt_nonneg (∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d)))
    (Real.sqrt_nonneg (∫ ξ,(b ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d))
  convert hh using 1 <;> ring

end HighDimPolya.FlatPartitionSystem

end
end

/-! ## Primary Cell Refinement -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def primaryCellRefinementSelected (J₂ : ℕ) : Option PrimaryGlobalLabel → Prop
  | none => False
  | some p => p.1.1≤J₂ ∧ p.2.1≤J₂

def primaryCellGraft {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf) : FlatCutTree d :=
  if primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)
    then SourceCellMask.cutTree e ss else .leaf

def primaryCellRefinedTree {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K)) :
    FlatCutTree d :=
  (primaryGlobalFlatTree coords count ρ hρ).bind (primaryCellGraft coords count J₂ ρ hρ e ss)

section
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
  (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))

local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss

theorem primaryCellRefinedTree_mixed :
    (U).fromOne.program.UsesMixedSplits e (ss.map SourceCellMask.split) (ρ/8) := by
  apply (U).run_usesMixedSplits e (ss.map SourceCellMask.split) (ρ/8) _ .initial (by trivial) ()
  apply (T).bind_usesMixedCuts G e _ _ (primaryGlobalFlatTree_mixed coords count ρ hρ e _)
  intro i
  unfold primaryCellGraft
  split
  · exact SourceCellMask.cutTree_mixed e ss (ρ/8)
  · trivial

def primaryCellOutputEquiv :
    (Σ i : (T).Leaf, (G i).Leaf) ≃ FlatPartitionIndex (U).fromOne.length :=
  (T).graftOutputEquiv G

def primaryCellInputEquiv :
    FlatPartitionIndex (T).fromOne.length ⊕ (Σ i : (T).Leaf, (G i).Node) ≃
      FlatPartitionIndex (U).fromOne.length :=
  (T).graftInputEquiv G

theorem primaryCellGraft_fourth (hs : SourceCellMask.DisjointFamily ss)
    (i : (T).Leaf) (ξ : Ambient d) :
    (∑ j : (G i).Leaf,(SourceCellMask.outputWeight (G i) j ξ)^4)≤2 ∧
      (∑ j : (G i).Node,(SourceCellMask.overlapWeight (G i) j ξ)^4)≤1 := by
  let bound := fun B : FlatCutTree d =>
    (∑ j : B.Leaf,(SourceCellMask.outputWeight B j ξ)^4)≤2 ∧
      (∑ j : B.Node,(SourceCellMask.overlapWeight B j ξ)^4)≤1
  change bound (G i)
  unfold primaryCellGraft
  split
  · exact ⟨SourceCellMask.cutTree_output_fourth e ss hs ξ,
      SourceCellMask.cutTree_overlap_fourth e ss hs ξ⟩
  · let : IsEmpty ((.leaf : FlatCutTree d).Node) := inferInstanceAs (IsEmpty Empty)
    have hc : Fintype.card ((.leaf : FlatCutTree d).Leaf)=1 := Fintype.card_unit
    norm_num [bound,SourceCellMask.outputWeight,FlatCutTree.fromOne_leaf_weight,
      FlatCutTree.leafCuts,Fintype.sum_empty,hc]

theorem primaryCellRefined_fourth (hs : SourceCellMask.DisjointFamily ss)
    (i : (T).Leaf) (ξ : Ambient d) :
    (∑ j : (G i).Leaf,
      ((U).fromOne.program.evaluate.output ξ (primaryCellOutputEquiv coords count J₂ ρ hρ e ss ⟨i,j⟩))^4)≤
        (SourceCellMask.outputWeight T i ξ)^4*2 ∧
    (∑ j : (G i).Node,
      ((U).fromOne.program.evaluate.input ξ (primaryCellInputEquiv coords count J₂ ρ hρ e ss (.inr ⟨i,j⟩)))^4)≤
        (SourceCellMask.outputWeight T i ξ)^4 := by
  have h := primaryCellGraft_fourth coords count J₂ ρ hρ e ss hs i ξ
  constructor
  · change (∑ j : (G i).Leaf,(((T).bind G).fromOne.program.evaluate.output ξ
      ((T).graftOutputEquiv G ⟨i,j⟩))^4)≤_
    simp_rw [(T).graftOutputEquiv_weight,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  · change (∑ j : (G i).Node,(((T).bind G).fromOne.program.evaluate.input ξ
      ((T).graftInputEquiv G (.inr ⟨i,j⟩)))^4)≤_
    simp_rw [(T).graftInputEquiv_new_weight,mul_pow,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq (mul_one _)

theorem primaryCellRefined_count (ξ : Ambient d) (q E : ℝ) :
    (∑ k,if E≤q*((T).fromOne.program.evaluate.input ξ k)^2 then 1 else 0 : ℕ)+
      (∑ i : (T).Leaf,∑ j : (G i).Node,
        if E≤q*(SourceCellMask.outputWeight T i ξ*SourceCellMask.overlapWeight (G i) j ξ)^2
          then 1 else 0 : ℕ)=
      ∑ i : (T).Leaf,∑ j : (G i).Leaf,
        if E≤q*(SourceCellMask.outputWeight T i ξ*SourceCellMask.outputWeight (G i) j ξ)^2
          then 1 else 0 := by
  have h := ((T).bind G).fromOne_inclusive_count ξ q E
  rw [← ((T).graftInputEquiv G).sum_comp (fun k => if
      E≤q*(((T).bind G).fromOne.program.evaluate.input ξ k)^2 then (1:ℕ) else 0),
    ← ((T).graftOutputEquiv G).sum_comp (fun k => if
      E≤q*(((T).bind G).fromOne.program.evaluate.output ξ k)^2 then (1:ℕ) else 0),
    Fintype.sum_sum_type] at h
  simp only [Fintype.sum_sigma,(T).graftInputEquiv_old_weight,(T).graftInputEquiv_new_weight,
    (T).graftOutputEquiv_weight] at h
  exact h

end
end HighDimPolya

end
end
