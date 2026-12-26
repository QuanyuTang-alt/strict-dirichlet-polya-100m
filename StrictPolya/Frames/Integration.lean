/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.Geometry
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

/-! # Random frames, expected bounds and integration -/

/-! ## Haar probability on orthogonal frames -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}


abbrev Frame (d : ℕ) := ↥(unitary (Ambient d →L[ℝ] Ambient d))

instance : IsTopologicalGroup (Frame d) := by
  let : ContinuousStar (Ambient d →L[ℝ] Ambient d) := ⟨adjoint.continuous⟩
  infer_instance

def allFrames (d : ℕ) : PositiveCompacts (Frame d) :=
  ⟨⟨univ,isCompact_univ⟩,by change (interior (univ : Set (Frame d))).Nonempty; simp⟩

def law (d : ℕ) : Measure (Frame d) := Measure.haarMeasure (allFrames d)

instance : IsProbabilityMeasure (law d) :=
  ⟨Measure.haarMeasure_self (K₀ := allFrames d)⟩

instance : (law d).IsHaarMeasure := by unfold law; infer_instance

instance : (law d).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have hm : Measurable (fun u : Frame d => u*g) := by fun_prop
    refine ((Measure.haarMeasure_eq_iff (allFrames d) (Measure.map (fun u => u*g) (law d))).mpr ?_).symm
    change Measure.map _ _ univ = _
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]

/-- Frame coordinates to ambient coordinates. -/
def iso (U : Frame d) : Ambient d ≃ₗᵢ[ℝ] Ambient d := Unitary.linearIsometryEquiv U

def ofIso (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) : Frame d := Unitary.linearIsometryEquiv.symm R

@[simp] theorem iso_ofIso (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) : iso (ofIso R) = R :=
  Unitary.linearIsometryEquiv.apply_symm_apply R

@[simp] theorem iso_mul (U V : Frame d) (x : Ambient d) :
    iso (U*V) x = iso U (iso V x) := rfl

@[simp] theorem iso_inv (U : Frame d) : iso U⁻¹ = (iso U).symm :=
  map_inv Unitary.linearIsometryEquiv U

theorem iso_cont : Continuous (fun p : Frame d × Ambient d => iso p.1 p.2) :=
  (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd

theorem iso_symm_cont : Continuous (fun p : Frame d × Ambient d => (iso p.1).symm p.2) := by
  simp_rw [← iso_inv]
  exact iso_cont.comp (continuous_fst.inv.prodMk continuous_snd)

theorem left (U : Frame d) : MeasurePreserving (fun V => U*V) (law d) (law d) :=
  measurePreserving_mul_left (law d) U

theorem right (U : Frame d) : MeasurePreserving (fun V => V*U) (law d) (law d) :=
  measurePreserving_mul_right (law d) U

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_left (U : Frame d) (g : Frame d → E) :
    (∫ V, g (U*V) ∂law d) = ∫ V, g V ∂law d :=
  (left U).integral_comp (MeasurableEquiv.mulLeft U).measurableEmbedding g

theorem integral_right (U : Frame d) (g : Frame d → E) :
    (∫ V, g (V*U) ∂law d) = ∫ V, g V ∂law d :=
  (right U).integral_comp (MeasurableEquiv.mulRight U).measurableEmbedding g

end Frames
end StrictPolya
end
end

/-! ## Integrable upper bounds for framewise estimates

The Hilbert space of functions on a rotated open set need not be given a
measurable family structure. Only a scalar upper bound for each expense
will enter the final average. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {b c : ℝ}

def Expected (μ : Measure X) (f : X → ℝ) (b : ℝ) : Prop :=
  ∃ g, Integrable g μ ∧ (∫ x, g x ∂μ) ≤ b ∧ ∀ᵐ x ∂μ, f x ≤ g x

namespace Expected

theorem of_integral (hf : Integrable f μ) (h : (∫ x, f x ∂μ) ≤ b) : Expected μ f b :=
  ⟨f,hf,h,ae_of_all _ fun _ => le_rfl⟩

theorem of_const [IsProbabilityMeasure μ] (b : ℝ) : Expected μ (fun _ => b) b :=
  of_integral (integrable_const _) (by simp)

theorem integral_le (h : Expected μ f b) (hf : Integrable f μ) : (∫ x, f x ∂μ) ≤ b := by
  obtain ⟨g,hg,hl,he⟩ := h
  exact (integral_mono_ae hf hg he).trans hl

theorem bound [IsProbabilityMeasure μ] (h : Expected μ (fun _ => c) b) : c ≤ b := by
  simpa using h.integral_le (integrable_const _)

theorem le (h : Expected μ f b) (hl : b ≤ c) : Expected μ f c := by
  obtain ⟨g,hg,hm,he⟩ := h
  exact ⟨g,hg,hm.trans hl,he⟩

theorem mono_ae (h : Expected μ f b) (hl : ∀ᵐ x ∂μ, g x ≤ f x) : Expected μ g b := by
  obtain ⟨g,hg,hm,he⟩ := h
  exact ⟨g,hg,hm,hl.and he |>.mono fun _ hh => hh.1.trans hh.2⟩

theorem mono (h : Expected μ f b) (hl : ∀ x, g x ≤ f x) : Expected μ g b :=
  h.mono_ae (ae_of_all _ hl)

theorem add (h : Expected μ f b) (k : Expected μ g c) :
    Expected μ (fun x => f x + g x) (b+c) := by
  obtain ⟨u,hu,hm,he⟩ := h
  obtain ⟨v,hv,hn,hf⟩ := k
  refine ⟨fun x => u x + v x,hu.add hv,?_,(he.and hf).mono fun _ hh => add_le_add hh.1 hh.2⟩
  rw [integral_add hu hv]
  exact add_le_add hm hn

theorem scale (h : Expected μ f b) (hc : 0 ≤ c) :
    Expected μ (fun x => c * f x) (c*b) := by
  obtain ⟨u,hu,hm,he⟩ := h
  exact ⟨fun x => c * u x,hu.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm hc,
    he.mono fun _ hh => mul_le_mul_of_nonneg_left hh hc⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (b : ι → ℝ)
    (h : ∀ i ∈ s, Expected μ (f i) (b i)) :
    Expected μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_integral (integrable_zero _ _ _) (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem zero : Expected μ (fun _ => 0) 0 := of_integral (integrable_zero _ _ _) (by simp)

theorem nonneg (h : Expected μ f b) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) : 0 ≤ b := by
  obtain ⟨g,_,hm,he⟩ := h
  exact (integral_nonneg_of_ae ((hf.and he).mono fun _ hh => hh.1.trans hh.2)).trans hm

end Expected

end StrictPolya
end
end

/-! ## Upper bounds through limits and repeated integration -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Expected
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → ℝ} {b : ℝ}


theorem of_lintegral {G : X → ℝ≥0∞} (hm : AEMeasurable G μ) (hb : 0 ≤ b)
    (hl : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal b) (he : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ G x) :
    Expected μ f b := by
  have hi := (hl.trans_lt ENNReal.ofReal_lt_top).ne
  have hf := ae_lt_top' hm hi
  refine ⟨fun x => (G x).toReal,integrable_toReal_of_lintegral_ne_top hm hi,?_,?_⟩
  · rw [integral_toReal hm hf]; exact (ENNReal.le_ofReal_iff_toReal_le hi hb).mp hl
  · filter_upwards [hf,he] with x hx h
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp h

theorem limit {F : ℕ → X → ℝ} {c : ℕ → ℝ} (h : ∀ n, Expected μ (F n) (c n))
    (hp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x) (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hc : Tendsto c atTop (𝓝 b)) : Expected μ f b := by
  have hb : 0 ≤ b := ge_of_tendsto hc (Eventually.of_forall fun n => (h n).nonneg (hp n))
  unfold Expected at h
  choose g hi hl he using h
  let G (n : ℕ) (x : X) := ENNReal.ofReal (g n x)
  have hm (n : ℕ) : AEMeasurable (G n) μ := (hi n).aemeasurable.ennreal_ofReal
  refine of_lintegral (AEMeasurable.liminf hm) hb ?_ ?_
  · apply (lintegral_liminf_le' hm).trans
    rw [← (ENNReal.tendsto_ofReal hc).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have hn : 0 ≤ᵐ[μ] g n := ((hp n).and (he n)).mono fun _ hx => hx.1.trans hx.2
    dsimp only [G]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) hn]
    exact ENNReal.ofReal_le_ofReal (hl n)
  · filter_upwards [ht,ae_all_iff.mpr he] with x hx he'
    rw [← (ENNReal.tendsto_ofReal hx).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (he' n))

theorem limit_const {F : ℕ → X → ℝ} (h : ∀ n, Expected μ (F n) b)
    (hp : ∀ n, ∀ x, 0 ≤ F n x) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Expected μ f b :=
  limit h (fun n => ae_of_all _ (hp n)) (ae_of_all _ ht) tendsto_const_nhds

theorem of_nonneg (h : Expected μ f b) (hm : AEStronglyMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ b := by
  obtain ⟨g,hg,hl,he⟩ := h
  have hi : Integrable f μ := by
    apply hg.mono' hm
    filter_upwards [hp,he] with x h1 h2
    rwa [Real.norm_of_nonneg h1]
  exact ⟨hi,(integral_mono_ae hi hg he).trans hl⟩

variable [SFinite μ] [SFinite ν]

theorem product {F : X → Y → ℝ} {c : Y → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hp : ∀ x y, 0 ≤ F x y) (hi : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x y) (c y)) :
    Integrable (Function.uncurry F) (μ.prod ν) ∧
    (∫ p, F p.1 p.2 ∂μ.prod ν) ≤ ∫ y, c y ∂ν := by
  have ht : ∀ᵐ y ∂ν, Integrable (fun x => F x y) μ ∧ (∫ x, F x y ∂μ) ≤ c y := by
    filter_upwards [h,hm.prodMk_right] with y hy hg
    exact hy.of_nonneg hg (ae_of_all _ fun x => hp _ _)
  have hj : Integrable (fun y => ∫ x, F x y ∂μ) ν := by
    apply hi.mono' (hm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
    filter_upwards [ht] with y hy
    change ‖∫ x, F x y ∂μ‖ ≤ c y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hp _ _)]
    exact hy.2
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff' hm).mpr
    exact ⟨ht.mono fun _ h' => h'.1,by
      simpa only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hp _ _)] using hj⟩
  exact ⟨hF,(integral_prod_symm _ hF).trans_le (integral_mono_ae hj hi
    (ht.mono fun _ h' => h'.2))⟩

theorem integrate {F : X → Y → ℝ} {c : Y → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hp : ∀ x y, 0 ≤ F x y) (hi : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x y) (c y)) :
    Expected μ (fun x => ∫ y, F x y ∂ν) (∫ y, c y ∂ν) := by
  obtain ⟨hi',hb⟩ := product hm hp hi h
  exact of_integral hi'.integral_prod_left ((integral_integral hi').trans_le hb)

end Expected
end StrictPolya
end
end

/-! ## A common sequence of finite quadratures

Choose a single sequence valid for every continuous test on a compact space
and for a specified integrable majorant. This avoids any choice of a
measurable family of bases for varying Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Expected
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → ℝ} {b : ℝ}

open TopologicalSpace ProbabilityTheory
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {q : Y → K}


def sample (y : ℕ → Y) (n : ℕ) (g : Y → ℝ) := (∑ i ∈ Finset.range n, g (y i)) / n

omit [MeasurableSpace Y] in
theorem sample_dist (y : ℕ → Y) (n : ℕ) {g h : Y → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hle : ∀ x, dist (g x) (h x) ≤ a) :
    dist (sample y n g) (sample y n h) ≤ a := by
  by_cases hn : n = 0
  · simpa [hn,sample] using ha
  rw [dist_eq_norm,sample,sample,← sub_div,← Finset.sum_sub_distrib,norm_div,
    Real.norm_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  rw [mul_comm]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.range n)
      (fun i _ => show ‖g (y i) - h (y i)‖ ≤ a by rw [← dist_eq_norm]; exact hle _)

variable [IsProbabilityMeasure ν]

omit [SecondCountableTopology K] [T2Space K] in
theorem comp_int (hq : Measurable q) (f : C(K,ℝ)) : Integrable (f ∘ q) ν := by
  apply (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hq).aestronglyMeasurable
  exact ae_of_all _ fun _ => f.norm_coe_le_norm _

theorem dense_sampling (hq : Measurable q) {y : ℕ → Y}
    (h : ∀ i, Tendsto (fun n => sample y n (denseSeq C(K,ℝ) i ∘ q)) atTop
      (𝓝 (∫ v, denseSeq C(K,ℝ) i (q v) ∂ν))) (f : C(K,ℝ)) :
    Tendsto (fun n => sample y n (f ∘ q)) atTop (𝓝 (∫ v, f (q v) ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := (denseRange_denseSeq C(K,ℝ)).exists_dist_lt f (by positivity : 0 < ε/3)
  let g := denseSeq C(K,ℝ) i
  have hd : ∀ x, dist ((f ∘ q) x) ((g ∘ q) x) ≤ ε/3 :=
    fun x => (ContinuousMap.dist_apply_le_dist (q x)).trans (dist_comm f g ▸ hi.le)
  have he : dist (∫ x, g (q x) ∂ν) (∫ x, f (q x) ∂ν) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm]
    erw [← integral_sub (comp_int hq f) (comp_int hq g)]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ:=ν) (f := fun x => (f ∘ q) x - (g ∘ q) x)
      (ae_of_all _ fun x => by rw [← dist_eq_norm]; exact hd x)
  filter_upwards [Metric.tendsto_nhds.mp (h i) (ε/3) (by positivity)] with n hn
  have h1 := sample_dist y n (by positivity : 0 ≤ ε/3) hd
  exact (dist_triangle4 _ (sample y n (g ∘ q)) (∫ x, g (q x) ∂ν) _).trans_lt
    ((add_le_add (add_le_add le_rfl le_rfl) le_rfl).trans_lt (by
      change dist (sample y n (f ∘ q)) (sample y n (g ∘ q)) +
        dist (sample y n (g ∘ q)) (∫ x, g (q x) ∂ν) +
        dist (∫ x, g (q x) ∂ν) (∫ x, f (q x) ∂ν) < ε
      unfold g at *
      linarith only [he,h1,hn]))

theorem exists_sampling (hq : Measurable q) {c : Y → ℝ} (hc : Integrable c ν)
    {p : Y → Prop} (hp : ∀ᵐ v ∂ν, p v) :
    ∃ y : ℕ → Y, (∀ i, p (y i)) ∧
      Tendsto (fun n => sample y n c) atTop (𝓝 (∫ v, c v ∂ν)) ∧
      ∀ f : C(K,ℝ), Tendsto (fun n => sample y n (f ∘ q)) atTop (𝓝 (∫ v, f (q v) ∂ν)) := by
  obtain ⟨Ω,m,P,Z,hZ,hL,hI,hP⟩ := exists_iid ℕ ν
  have h (f : Y → ℝ) (hf : Integrable f ν) :
      ∀ᵐ ω ∂P, Tendsto (fun n => sample (fun i => Z i ω) n f) atTop (𝓝 (∫ v, f v ∂ν)) := by
    have hi := hI.comp₀ (fun _ => f) (fun i => (hZ i).aemeasurable) (fun i => by rw [(hL i).map_eq]; exact hf.aemeasurable)
    have hh := strong_law_ae_real (μ:=P) (fun i => f ∘ Z i) ((hL 0).integrable_comp hf)
      (fun _ _ hij => hi.indepFun hij)
      (fun i => ((hL i).identDistrib (hL 0)).comp_of_aemeasurable
        (by rw [(hL i).map_eq]; exact hf.aemeasurable))
    rw [(hL 0).integral_comp hf.aestronglyMeasurable] at hh
    exact hh
  have hp' (i) : ∀ᵐ ω ∂P, p (Z i ω) :=
    ae_of_ae_map (hZ i).aemeasurable (by rw [(hL i).map_eq]; exact hp)
  have he := ae_all_iff.mpr fun i => h _ (comp_int hq (denseSeq C(K,ℝ) i))
  obtain ⟨ω,hw,hw',hw''⟩ := ((ae_all_iff.mpr hp').and ((h c hc).and he)).exists
  exact ⟨fun i => Z i ω,hw,hw',dense_sampling hq hw''⟩

end Expected
end StrictPolya
end
end

/-! ## Integration of continuous parameter families of upper bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Expected
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → ℝ} {b : ℝ}

open TopologicalSpace ProbabilityTheory
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {q : Y → K}


theorem integrate_test [IsProbabilityMeasure ν] (hq : Measurable q)
    {F : X → C(K,ℝ)} (hp : ∀ x y, 0 ≤ F x y) {c : Y → ℝ} (hc : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x (q y)) (c y)) :
    Expected μ (fun x => ∫ y, F x (q y) ∂ν) (∫ y, c y ∂ν) := by
  obtain ⟨y,hy,ht,hl⟩ := exists_sampling hq hc h
  apply Expected.limit (F := fun n x => sample y n (F x ∘ q)) (c := fun n => sample y n c)
    _ _ (ae_of_all μ fun x => hl (F x)) ht
  · intro n
    have he := (Expected.sum (Finset.range n) (fun i x => F x (q (y i)))
      (fun i => c (y i)) (fun i _ => hy i)).scale (inv_nonneg.mpr (Nat.cast_nonneg n))
    simpa only [sample,Function.comp_apply,div_eq_inv_mul] using! he
  · intro n
    exact ae_of_all _ fun x => div_nonneg
      (Finset.sum_nonneg (fun _ _ => hp _ _)) (Nat.cast_nonneg _)

theorem integrate_finite [IsFiniteMeasure ν] (hq : Measurable q)
    {F : X → C(K,ℝ)} (hp : ∀ x y, 0 ≤ F x y) {c : Y → ℝ} (hc : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x (q y)) (c y)) :
    Expected μ (fun x => ∫ y, F x (q y) ∂ν) (∫ y, c y ∂ν) := by
  by_cases hν : ν = 0
  · simp only [hν,integral_zero_measure]; exact Expected.zero
  have hn := Measure.measure_univ_ne_zero.mpr hν
  have ht := measure_ne_top ν univ
  let p := (ν univ)⁻¹ • ν
  have : IsProbabilityMeasure p :=
    ⟨by exact ENNReal.inv_mul_cancel hn ht⟩
  have he := integrate_test (ν:=p) hq hp (hc.smul_measure (ENNReal.inv_ne_top.mpr hn))
    (h.filter_mono Measure.smul_absolutelyContinuous.ae_le)
  have hs := he.scale (ENNReal.toReal_nonneg (a := ν univ))
  have h0 : (ν univ).toReal ≠ 0 := (ENNReal.toReal_pos hn ht).ne'
  simpa only [p,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_inv_cancel_left₀ h0]
    using hs

variable [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [BorelSpace Y]
  [IsFiniteMeasure ν]

theorem continuousOn_integral {s : Set Y} (hs : IsCompact s) (hy : ∀ᵐ y ∂ν, y ∈ s)
    {F : X → Y → ℝ} (hp : ∀ x, ∀ y ∈ s, 0 ≤ F x y) (hf : ∀ x, ContinuousOn (F x) s)
    {c : Y → ℝ} (hc : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x y) (c y)) :
    Expected μ (fun x => ∫ y, F x y ∂ν) (∫ y, c y ∂ν) := by
  by_cases hν : ν = 0
  · simp only [hν,integral_zero_measure]; exact Expected.zero
  have : NeZero ν := ⟨hν⟩
  obtain ⟨w,hw⟩ := hy.exists
  let r (y : Y) : s := if ht : y ∈ s then ⟨y,ht⟩ else ⟨w,hw⟩
  have hr : Measurable r := Measurable.dite (f:=id) measurable_id
    (g:=fun _ => (⟨w,hw⟩ : s)) measurable_const hs.measurableSet
  let L (x : X) : C(s,ℝ) := ⟨s.domRestrict (F x),continuousOn_iff_continuous_domRestrict.mp (hf x)⟩
  have he (x) (y) (ht : y ∈ s) : L x (r y) = F x y := by simp [L,r,ht]
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hi : ∀ᵐ y ∂ν, Expected μ (fun x => L x (r y)) (c y) := by
    filter_upwards [hy,h] with y hs' h'
    simp_rw [fun x => he x y hs']; exact h'
  refine (integrate_finite hr (F:=L) (fun x y => hp _ _ y.2) hc hi).mono fun x => ?_
  exact le_of_eq (integral_congr_ae (hy.mono fun y ht => (he x y ht).symm))

theorem continuous_integral [CompactSpace Y] {F : X → Y → ℝ}
    (hp : ∀ x y, 0 ≤ F x y) (hf : ∀ x, Continuous (F x))
    {c : Y → ℝ} (hc : Integrable c ν)
    (h : ∀ᵐ y ∂ν, Expected μ (fun x => F x y) (c y)) :
    Expected μ (fun x => ∫ y, F x y ∂ν) (∫ y, c y ∂ν) :=
  continuousOn_integral isCompact_univ (ae_of_all _ fun _ => mem_univ _)
    (fun x y _ => hp x y) (fun x => (hf x).continuousOn) hc h

end Expected
end StrictPolya
end
end
