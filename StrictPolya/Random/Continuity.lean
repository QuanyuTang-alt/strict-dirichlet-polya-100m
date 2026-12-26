/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi
public import StrictPolya.Multipliers.Cost

/-! # The sample probability space and multiplier continuity -/

/-! ## Product probability and conditioning in one signed variable -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


/-- Replacing a single coordinate by a fresh independent copy preserves the law. -/
theorem update_preserving {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) :
    MeasurePreserving (fun p : (ι → X) × X => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update',Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t (j : ι) := if j = i then (univ : Set X) else s j
  have he : (fun p : (ι → X) × X => Function.update p.1 i p.2) ⁻¹' univ.pi s =
      (univ.pi t) ×ˢ s i := by
    ext ⟨x,y⟩
    simp only [mem_preimage,Set.mem_pi,mem_univ,forall_true_left,mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases hji : j = i
      · simp [t,hji]
      · simpa [t,hji] using h j
    · rintro ⟨h,hy⟩ j
      by_cases hji : j = i
      · subst j; simpa using hy
      · simpa [t,hji] using h j
  rw [Measure.map_apply measurable_update'
    ((measurableSet_pi (countable_univ : (univ : Set ι).Countable)).mpr (.inl fun j _ => hs j)),
    he,Measure.prod_prod,Measure.pi_pi]
  have hi : μ i (s i) = ∏ j, if j = i then μ j (s j) else 1 := by simp
  rw [hi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by by_cases hj : j = i <;> simp [t,hj]

abbrev Main := Icc (-1:ℝ) 1

def mainLaw : Measure Main := Measure.comap Subtype.val shiftLaw

theorem main_preserving : MeasurePreserving (fun x : Main => x.val) mainLaw shiftLaw := by
  refine ⟨measurable_subtypeVal,?_⟩
  rw [mainLaw,map_comap_subtypeVal measurableSet_Icc,Measure.restrict_eq_self_of_ae_mem ae_shiftLaw]

instance : IsProbabilityMeasure mainLaw := by
  refine ⟨?_⟩
  simpa using main_preserving.measure_preimage (MeasurableSet.univ.nullMeasurableSet)

def flip (σ : ℝ) (hσ : |σ| = 1) (b : Main) : Main :=
  ⟨σ * b.val,abs_le.mp (by rw [abs_mul,hσ,one_mul]; exact abs_le.mpr b.property)⟩

theorem flip_preserving (σ : ℝ) (hσ : |σ| = 1) :
    MeasurePreserving (flip σ hσ) mainLaw mainLaw := by
  have hc : Continuous (flip σ hσ) :=
    (continuous_const.mul continuous_subtypeVal).subtype_mk _
  have hm : MeasurePreserving (fun x : ℝ => σ*x) shiftLaw shiftLaw := by
    refine ⟨by fun_prop,?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with h|h
    · simp [h, show (fun x : ℝ => x) = id by rfl]
    · simpa [h] using shiftLaw_neg
  have he : Measure.map Subtype.val (Measure.map (flip σ hσ) mainLaw) =
      Measure.map (fun x : Main => x.val) mainLaw := by
    rw [Measure.map_map measurable_subtypeVal hc.measurable,main_preserving.map_eq]
    exact (hm.comp main_preserving).map_eq
  refine ⟨hc.measurable,?_⟩
  have emb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
  ext s hs
  have he' := congrArg (fun μ : Measure ℝ => μ (Subtype.val '' s)) he
  simpa only [Measure.map_apply measurable_subtypeVal (emb.measurableSet_image' hs),
    Set.preimage_image_eq _ Subtype.val_injective] using he'

abbrev Triples (d : ℕ) := Fin d → Fin 3 → unitInterval

abbrev Sample (d : ℕ) := Triples d × (Index d → Main)

def law (d : ℕ) : Measure (Sample d) :=
  volume.prod (Measure.pi (fun _ : Index d => mainLaw))

instance : IsProbabilityMeasure (law d) := by unfold law; infer_instance

def key (i : Index (4*d)) : Index d := i.map axis

def polarity (i : Index (4*d)) : ℝ := i.elim 1 Rows.sign

theorem polarity_abs (i : Index (4*d)) : |polarity i| = 1 := by
  cases i with
  | some k => exact sign_abs k
  | none => exact abs_one

def set (i : Index (4*d)) (ω : Sample d) (b : Main) : Sample d :=
  (ω.1,Function.update ω.2 (key i) (flip (polarity i) (polarity_abs i) b))

theorem set_preserving (i : Index (4*d)) :
    MeasurePreserving (fun p : Sample d × Main => set i p.1 p.2)
      ((law d).prod mainLaw) (law d) := by
  let μ (j : Index d) := mainLaw
  have hi := (update_preserving μ (key i)).comp
    ((MeasurePreserving.id (Measure.pi μ)).prod (flip_preserving _ (polarity_abs i)))
  exact ((MeasurePreserving.id (volume : Measure (Triples d))).prod hi).comp
    (measurePreserving_prodAssoc _ _ _)

theorem condition_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sample d → E} (hf : Integrable f (law d)) (i : Index (4*d)) :
    Integrable (fun ω => ∫ b, f (set i ω b) ∂mainLaw) (law d) :=
  ((set_preserving i).integrable_comp_of_integrable hf).integral_prod_left

theorem condition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sample d → E} (hf : Integrable f (law d)) (i : Index (4*d)) :
    (∫ ω, f ω ∂law d) = ∫ ω, ∫ b, f (set i ω b) ∂mainLaw ∂law d := by
  have hp := set_preserving i
  have h := hf.aestronglyMeasurable
  rw [← hp.map_eq] at h
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable h]
  exact integral_prod _ (hp.integrable_comp_of_integrable hf)

theorem main_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ b : Main, f b.val ∂mainLaw) = ∫ x, f x ∂shiftLaw :=
  main_preserving.integral_comp (MeasurableEmbedding.subtypeVal measurableSet_Icc) f

end Random
end StrictPolya
end
end

/-! ## Shift, row, and conditioned weight at a sample point -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


def z (ω : Sample d) : Ambient d :=
  WithLp.toLp 2 (fun j => (ω.2 (some j)).val)

def main₀ (ω : Sample d) := (ω.2 none).val

def average3 (a : Fin 3 → unitInterval) := (∑ i, (a i).val) / 3

def u (ω : Sample d) : Ambient d :=
  WithLp.toLp 2 (fun j => average3 (ω.1 j))

theorem hz (ω : Sample d) (j : Fin d) : |z ω j| ≤ 1 :=
  abs_le.mpr (ω.2 (some j)).property

theorem hz₀ (ω : Sample d) : |main₀ ω| ≤ 1 := abs_le.mpr (ω.2 none).property

theorem average3_mem (a : Fin 3 → unitInterval) : average3 a ∈ Icc (0:ℝ) 1 := by
  have ht : (∑ i, (a i).val) ≤ ∑ _ : Fin 3, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => (a i).property.2
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (a i).property.1) (by norm_num),?_⟩
  rw [average3,div_le_one (by norm_num)]
  simpa using ht

theorem hu (ω : Sample d) (j : Fin d) (_ : j.val < 1500) : u ω j ∈ Icc (0:ℝ) 1 :=
  average3_mem _

def realized (hd : 100000000 ≤ d) (ω : Sample d) : Shift d :=
  ⟨hd,frequencyShift (z ω) (u ω),main₀ ω,frequencyShift_bound (hz ω) (hu ω),hz₀ ω⟩

theorem set_set (i : Index (4*d)) (ω : Sample d) (a b : Main) :
    set i (set i ω a) b = set i ω b := by simp only [set,Function.update_idem]

theorem u_set (i : Index (4*d)) (ω : Sample d) (b : Main) : u (set i ω b) = u ω := rfl

theorem z_set (k : Fin (4*d)) (ω : Sample d) (b : Main) :
    z (set (some k) ω b) (axis k) = Rows.sign k * b.val := by
  change (Function.update ω.2 (some (axis k)) _ (some (axis k))).val = _
  rw [Function.update_self]
  rfl

theorem z_other (k : Fin (4*d)) (ω : Sample d) (b : Main)
    {j : Fin d} (hj : j ≠ axis k) :
    z (set (some k) ω b) j = z ω j := by
  simp [z,set,key,hj]

theorem z_center (ω : Sample d) (b : Main) : z (set none ω b) = z ω := by
  ext j
  simp [z,set,key]

theorem main₀_set (ω : Sample d) (b : Main) : main₀ (set none ω b) = b.val := by
  simp [main₀,set,key,flip,polarity]

theorem main₀_axis (k : Fin (4*d)) (ω : Sample d) (b : Main) :
    main₀ (set (some k) ω b) = main₀ ω := by simp [main₀,set,key]

def origin : Main := ⟨0,by norm_num⟩

variable (hd : 100000000 ≤ d) (i : Index (4*d)) (ω : Sample d)

def line : Line i where
  toShift := realized hd (set i ω origin)
  center := by rintro rfl; exact main₀_set ω origin
  residual := by
    rintro k rfl
    change |frequencyShift (z _) (u _) (axis k)| ≤ _
    simp only [frequencyShift,WithLp.ofLp_toLp,z_set,u_set,origin,mul_zero,zero_add]
    split
    next he =>
      obtain ⟨h₁,h₂⟩ := hu ω (axis k) he
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    next => norm_num

theorem shift_ext {a b : Shift d} (he : a.ρ = b.ρ) (hc : a.z₀ = b.z₀) : a = b := by
  cases a; cases b
  simp_all

theorem realized_set (b : Main) :
    realized hd (set i ω b) = (line hd i ω).atShift b.val b.property := by
  have he : (realized hd (set i ω b)).ρ = (line hd i ω).shift b.val := by
    change frequencyShift (z _) (u _) =
      frequencyShift (z (set i ω origin)) (u (set i ω origin)) + Line.delta i b.val
    cases i with
    | none => simp only [z_center,u_set,Line.delta,add_zero]
    | some k =>
      ext j
      rw [PiLp.add_apply,u_set,u_set]
      by_cases hj : j = axis k
      · subst j
        simp only [frequencyShift,WithLp.ofLp_toLp,z_set,origin,Line.delta_apply]
        ring
      simp only [frequencyShift,WithLp.ofLp_toLp,z_other _ _ _ hj,Line.delta_other _ hj,add_zero]
  have hc : main₀ (set i ω b) = (line hd i ω).centerShift b.val := by
    change main₀ _ = if i = none then b.val else main₀ (set i ω origin)
    cases i with
    | none => simp only [main₀_set,↓reduceIte]
    | some k => simp [main₀_axis]
  exact shift_ext he hc

def w : RealSymbol d := (line hd i ω).weight

theorem w_set (b : Main) : w hd i (set i ω b) = w hd i ω := by
  have h : line hd i (set i ω b) = line hd i ω := by
    unfold line
    simp only [set_set]
  rw [w,w,h]

theorem w_nonneg (ξ : Ambient d) : 0 ≤ w hd i ω ξ :=
  (line hd i ω).weight_nonneg ξ

theorem T_set (b : Main) :
    ((realized hd (set i ω b)).weights.rootWeight (system d) i).op =
      (line hd i ω).family.T b.val := by
  rw [realized_set,(line hd i ω).family_apply b.val b.property]
  rfl

end Random
end StrictPolya
end
end

/-! ## Continuous dependence of the Fourier multipliers on the sample -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


lemma ambient_cont {X : Type} [TopologicalSpace X] {f : X → Ambient d}
    (h : ∀ j : Fin d, Continuous (fun x => f x j)) : Continuous f := by
  have h₁ := continuous_pi (f := fun x : X => (f x).ofLp) h
  have h₂ := (PiLp.continuous_toLp 2 _).comp h₁
  exact h₂

theorem z_cont : Continuous (z (d := d)) := by
  exact ambient_cont fun j => continuous_subtypeVal.comp ((continuous_apply (some j)).comp continuous_snd)

theorem main₀_cont : Continuous (main₀ (d := d)) :=
  continuous_subtypeVal.comp ((continuous_apply _).comp continuous_snd)

theorem u_cont : Continuous (u (d := d)) := by
  apply ambient_cont
  intro j
  change Continuous (fun ω : Sample d => average3 (ω.1 j))
  unfold average3
  fun_prop

theorem set_cont (i : Index (4*d)) : Continuous (Function.uncurry (set i)) := by
  have hf : Continuous (flip (polarity i) (polarity_abs i)) :=
    (continuous_const.mul continuous_subtypeVal).subtype_mk _
  exact (continuous_fst.comp continuous_fst).prodMk ((continuous_update (key i)).comp
    ((continuous_snd.comp continuous_fst).prodMk (hf.comp continuous_snd)))

variable (hd : 100000000 ≤ d) (i : Index (4*d))

theorem ρ_cont : Continuous (fun ω => (realized hd ω).ρ) := by
  apply ambient_cont
  intro j
  have hz' : Continuous (fun ω : Sample d => z ω j) :=
    (PiLp.continuous_apply _ _ _).comp z_cont
  have hu' : Continuous (fun ω : Sample d => u ω j) :=
    (PiLp.continuous_apply _ _ _).comp u_cont
  change Continuous (fun ω => shiftWidth d j * z ω j +
    if j.val < 1500 then 0.0005 * (u ω j - 1 / 2) else 0)
  refine (continuous_const.mul hz').add ?_
  by_cases hj : j.val < 1500
  · simp only [ite_eq_left hj]
    exact continuous_const.mul (hu'.sub continuous_const)
  · simp only [ite_eq_right hj]
    exact continuous_const

theorem line_cont : Continuous (fun ω => (line hd i ω).ρ) :=
  (ρ_cont hd).comp ((set_cont i).comp (continuous_id.prodMk continuous_const))

theorem delta_cont : Continuous (Line.delta i) := by
  cases i with
  | none => exact continuous_const
  | some k =>
    apply ambient_cont
    intro j
    change Continuous (fun b => Line.delta (some k) b j)
    by_cases hj : j = axis k
    · subst j; simp only [Line.delta_apply]; fun_prop
    · simp only [Line.delta_other _ hj]; exact continuous_const

/-- Fourier multiplier of a single row. -/
def top (ω : Sample d) := (realized hd ω).weights.rootWeight (system d) i

def T (ω : Sample d) : ScalarOp d := (top hd i ω).op

theorem signed_main (ω : Sample d) :
    ∃ b : Main, set i ω b = ω := by
  let σ := polarity i
  refine ⟨flip σ (polarity_abs i) (ω.2 (key i)),?_⟩
  have he : flip σ (polarity_abs i) (flip σ (polarity_abs i) (ω.2 (key i))) =
      ω.2 (key i) := by
    apply Subtype.ext
    change σ * (σ * _) = _
    rw [← mul_assoc,← sq,← sq_abs,show |σ| = 1 from polarity_abs i,one_pow,one_mul]
  unfold set
  rw [he,Function.update_eq_self]

theorem top_eq (ω : Sample d) (b : Main) :
    top hd i (set i ω b) = (line hd i ω).top b.val b.property := by
  rw [top,realized_set]; rfl

theorem T_norm (ω : Sample d) : ‖T hd i ω‖ ≤ 1 := by
  obtain ⟨b,hb⟩ := signed_main i ω
  conv_lhs => rw [← hb]
  rw [T,top_eq,← (line hd i ω).family_apply]
  exact (line hd i ω).family.bound b.val b.property

theorem T_sa (ω : Sample d) : IsSelfAdjoint (T hd i ω) := RealSymbol.selfAdjoint _

def gap (ω : Sample d) (ξ : Ambient d) := radialGap (ξ + (realized hd ω).ρ) -
  0.1 * (1 + main₀ ω) * centerTaper ξ

theorem gap_cont : Continuous (Function.uncurry (gap hd)) := by
  exact ((radialGap_continuous d).comp
    (continuous_snd.add ((ρ_cont hd).comp continuous_fst))).sub
      ((continuous_const.mul (continuous_const.add (main₀_cont.comp continuous_fst))).mul
        ((centerTaper_continuous d).comp continuous_snd))

def tMap (ω : Sample d) : C(carrier hd i,ℝ) :=
  ⟨fun ξ => Real.sqrt (Line.factorMap hd i ξ / gamma hd i ξ * levelProfile (gap hd ω ξ)),
    by
      exact (((Line.factorMap hd i).continuous.div (gamma hd i).continuous
        (fun ξ => (gamma_pos (hd := hd) (i := i) ξ).ne')).mul
        (continuous_levelProfile.comp ((gap_cont hd).comp
          (continuous_const.prodMk continuous_subtypeVal)))).sqrt⟩

theorem tMap_cont : Continuous (tMap hd i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((((Line.factorMap hd i).continuous.comp continuous_snd).div
    ((gamma hd i).continuous.comp continuous_snd)
    (fun v => (gamma_pos (hd := hd) (i := i) v.2).ne')).mul
    (continuous_levelProfile.comp ((gap_cont hd).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))))).sqrt

theorem T_eq (ω : Sample d) : T hd i ω = actR _ (tMap hd i ω) := by
  rw [T,actR_eq]
  congr 1
  apply RealSymbol.ext
  intro ξ
  obtain ⟨b,hb⟩ := signed_main i ω
  conv_lhs => rw [← hb,top_eq]
  change _ = Multipliers.extend (tMap hd i ω) ξ
  by_cases hξ : ξ ∈ carrier hd i
  · rw [extend_mem _ hξ]
    have hg : gap hd ω ξ = (line hd i ω).lowered b.val ξ := by
      have he := (congrArg (realized hd) hb.symm).trans (realized_set hd i ω b)
      unfold gap
      rw [he,show main₀ ω = (line hd i ω).centerShift b.val from
        congrArg Shift.z₀ he]
      rfl
    change _ = Real.sqrt (Multipliers.factor i ξ / gamma hd i ⟨ξ,hξ⟩ * levelProfile (gap hd ω ξ))
    rw [hg,gamma_eq,← Line.top_sq _ _ b.property, Real.sqrt_sq (Line.top_nonneg _ _ _ _)]
  rw [extend_out _ hξ,Line.top_out _ _ _ _ (mt (in_carrier hd) hξ)]

theorem T_cont : Continuous (T hd i) := by
  simp_rw [funext (T_eq hd i)]
  exact (actR _).continuous.comp (tMap_cont hd i)

end Random
end StrictPolya
end
end
