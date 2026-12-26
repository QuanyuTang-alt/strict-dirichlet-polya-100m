/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisDomination
public import StrictPolya.Geometry.AxisMass
public import StrictPolya.Heat
public import StrictPolya.Rows.Envelope
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.ShortOperator
import Mathlib.Tactic

/-! # Row measures and joint sampling -/

/-! ## The averaged normalized row measure and its weighted integral formula -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random
open scoped NNReal

variable {d : ℕ} (hd : 100000000 ≤ d) (i : Index (4*d))

def rowDensity (ξ : Ambient d) : ℝ≥0 :=
  (wbar hd i ξ * rowMajorant ξ / phaseDensity d).toNNReal

theorem rowDensity_apply (ξ : Ambient d) :
    (rowDensity hd i ξ:ℝ) = wbar hd i ξ * rowMajorant ξ / phaseDensity d :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg (wbar_nonneg hd i ξ) (rowMajorant_nonneg ξ))
    (phaseDensity_nonneg d))

theorem rowDensity_measurable : Measurable (rowDensity hd i) :=
  (((wbar hd i).meas.mul (rowMajorant_measurable d)).div_const _).real_toNNReal

theorem rowDensity_integrable :
    Integrable (fun ξ => (rowDensity hd i ξ:ℝ)) (angularFrequencyMeasure d) := by
  obtain ⟨a,ha⟩ := (wbar hd i).bound
  simp_rw [rowDensity_apply]
  exact ((rowMajorant_integrable hd).bdd_mul (wbar hd i).meas.aestronglyMeasurable
    (Filter.Eventually.of_forall ha)).div_const _

def rowMeasure : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => rowDensity hd i ξ)

instance rowMeasure_finite : IsFiniteMeasure (rowMeasure hd i) := by
  have hi := rowDensity_integrable hd i
  constructor
  rw [rowMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [ENNReal.coe_nnreal_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun ξ => (rowDensity hd i ξ).coe_nonneg)]
  exact ENNReal.ofReal_lt_top

theorem rowMeasure_support : ∀ᵐ ξ ∂rowMeasure hd i, ξ ∈ support i := by
  rw [rowMeasure,ae_withDensity_iff (rowDensity_measurable hd i).coe_nnreal_ennreal]
  filter_upwards with ξ
  intro hn
  by_contra h
  simp [rowDensity,wbar_support,h] at hn

theorem rowMeasure_integral (p : Ambient d → ℝ) :
    phaseDensity d * (∫ ξ, p ξ ∂rowMeasure hd i) =
      ∫ ξ, wbar hd i ξ * (rowMajorant ξ * p ξ) ∂angularFrequencyMeasure d := by
  rw [rowMeasure,integral_withDensity_eq_integral_smul (rowDensity_measurable hd i),
    ← integral_const_mul]
  have hv := phaseDensity_pos (d := d) (by omega)
  apply integral_congr_ae
  filter_upwards with ξ
  rw [NNReal.smul_def,smul_eq_mul,rowDensity_apply]
  field_simp

theorem rowMeasure_integrable_iff (p : Ambient d → ℝ) :
    Integrable p (rowMeasure hd i) ↔
      Integrable (fun ξ => wbar hd i ξ * (rowMajorant ξ * p ξ)) (angularFrequencyMeasure d) := by
  rw [rowMeasure,integrable_withDensity_iff_integrable_coe_smul (rowDensity_measurable hd i)]
  have hv := phaseDensity_pos (d := d) (by omega)
  have he (ξ : Ambient d) :
      (rowDensity hd i ξ:ℝ) • p ξ =
      (wbar hd i ξ * (rowMajorant ξ * p ξ)) / phaseDensity d := by
    rw [smul_eq_mul,rowDensity_apply]
    ring
  simp_rw [he]
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ hv.ne'] using h.mul_const (phaseDensity d)
  · exact fun h => h.div_const _

def Mass (p : Ambient d → ℝ) (c : ℝ) : Prop :=
  Integrable p (rowMeasure hd i) ∧ (∫ ξ, p ξ ∂rowMeasure hd i) ≤ c

namespace Mass

variable {hd} {i} {p q : Ambient d → ℝ} {b c : ℝ}

theorem mono (h : Mass hd i p b) (hbc : b ≤ c) : Mass hd i p c :=
  ⟨h.1,h.2.trans hbc⟩

theorem scale (h : Mass hd i p b) {t : ℝ} (ht : 0 ≤ t) :
    Mass hd i (fun ξ => t * p ξ) (t*b) := by
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 ht

theorem add (h : Mass hd i p b) (g : Mass hd i q c) :
    Mass hd i (fun ξ => p ξ + q ξ) (b+c) :=
  ⟨h.1.add g.1,(integral_add h.1 g.1).trans_le (add_le_add h.2 g.2)⟩

theorem dominated (h : Mass hd i p b) (hm : Measurable q)
    (hp : ∀ ξ, 0 ≤ q ξ) (hle : ∀ ξ ∈ support i, q ξ ≤ p ξ) : Mass hd i q b := by
  have he : q ≤ᵐ[rowMeasure hd i] p := (rowMeasure_support hd i).mono hle
  have hi := h.1.mono' hm.aestronglyMeasurable (show ∀ᵐ ξ ∂rowMeasure hd i, ‖q ξ‖ ≤ p ξ from by
    filter_upwards [he] with ξ hξ
    rw [Real.norm_eq_abs,abs_of_nonneg (hp ξ)]
    exact hξ)
  exact ⟨hi,(integral_mono_ae hi h.1 he).trans h.2⟩

theorem envelope (h : Mass hd i p b) :
    Envelope hd i (fun ξ => rowMajorant ξ * p ξ) (phaseDensity d * b) := by
  refine ⟨(rowMeasure_integrable_iff hd i p).mp h.1,?_⟩
  rw [← rowMeasure_integral]
  exact mul_le_mul_of_nonneg_left h.2 (phaseDensity_nonneg d)

end Mass

end StrictPolya.Rows
end
end

/-! ## The exact sample weight on each head row -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers

abbrev HeadIndex := Fin 1500
abbrev HeadPoint := Ambient 1500

variable {d : ℕ} {i : Fin (4*d)}

def headEmbed (hd : 100000000 ≤ d) (j : HeadIndex) : Fin d := ⟨j.val,by omega⟩
def headCoords (hd : 100000000 ≤ d) : Ambient d → HeadPoint := retainCoords (headEmbed hd)

def ownIndex (hd : 100000000 ≤ d) (hi : head (some i)) : HeadIndex :=
  ⟨(axis i).val,head_axis hd hi⟩

theorem headEmbed_injective (hd : 100000000 ≤ d) : Function.Injective (headEmbed hd) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val d) h)

@[simp] theorem headEmbed_own (hd : 100000000 ≤ d) (hi : head (some i)) :
    headEmbed hd (ownIndex hd hi) = axis i := rfl

@[simp] theorem ownIndex_val (hd : 100000000 ≤ d) (hi : head (some i)) :
    (ownIndex hd hi).val = (axis i).val := rfl

theorem headCoords_continuous (hd : 100000000 ≤ d) : Continuous (headCoords hd) :=
  retainCoords_continuous _

@[simp] theorem headCoords_apply (hd : 100000000 ≤ d) (ξ : Ambient d) (j : HeadIndex) :
    headCoords hd ξ j = ξ (headEmbed hd j) := rfl

theorem w_sample_continuous (hd : 100000000 ≤ d) (u : Index (4*d)) (ξ : Ambient d) :
    Continuous (fun ω => w hd u ω ξ) := by
  simp_rw [w_apply]
  by_cases h : ξ ∈ support u
  · simp only [dite_eq_left h]
    exact (cost_cont hd u).eval continuous_const
  · simp only [dite_eq_right h]
    exact continuous_const

theorem w_sample_integrable (hd : 100000000 ≤ d) (u : Index (4*d)) (ξ : Ambient d) :
    Integrable (fun ω => w hd u ω ξ) (law d) :=
  (w_sample_continuous hd u ξ).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem w_sample_measurable (hd : 100000000 ≤ d) (u : Index (4*d)) :
    Measurable (fun p : Ambient d × Sample d => w hd u p.2 p.1) := by
  let s : Set (Ambient d × Sample d) := Prod.fst ⁻¹' support u
  let f (p : Ambient d × Sample d) := w hd u p.2 p.1
  have he : f = s.indicator f := by
    funext p
    by_cases h : p.1 ∈ support u
    · exact (indicator_of_mem (show p ∈ s from h) f).symm
    · rw [indicator_of_notMem (show p ∉ s from h)]
      exact (w_apply hd u p.2 p.1).trans (dite_eq_right h)
  change Measurable f
  rw [he]
  apply continuousOn_indicator_measurable _ ((support_measurableSet _).preimage measurable_fst)
  rw [continuousOn_iff_continuous_domRestrict]
  let e : s → carrier hd u := fun p => ⟨p.val.1,in_carrier hd p.property⟩
  have hc : Continuous e := (continuous_subtypeVal.fst).subtype_mk _
  exact (((cost_cont hd u).comp continuous_subtypeVal.snd).eval hc).congr
    (fun p => ((w_apply hd u _ _).trans (dite_eq_left p.property)).symm)

theorem headWeight_eq (hd : 100000000 ≤ d) (hi : head (some i))
    (ω : Sample d) {ξ : Ambient d} (hx : ξ ∈ support (some i)) :
    w hd (some i) ω ξ * rowMajorant ξ =
      headProfileMass (line hd (some i) ω).ρ (axis i) (Rows.sign i)
        (shiftWidth d (axis i)) ξ := by
  let v : carrier hd (some i) := ⟨ξ,in_carrier hd hx⟩
  have he : rowMajorant ξ = gamma hd (some i) v := (gamma_eq v).symm
  rw [w_apply,dite_eq_left hx,cost_head hd (head_first hd hi) (head_axis hd hi),he,
    headWeight_cancel _ _ _ _ (gamma_pos v).ne']
  rfl

def ownDensity (i : Fin (4*d)) (x : ℝ) : ℝ :=
  (Icc (lowerEdge (axis i)) 2.4).indicator
    (fun y => axisDensity (shiftWidth d (axis i)) y / widthRatio (shiftWidth d (axis i)))
    (Rows.sign i*x)

theorem ownDensity_nonneg (hd : 100000000 ≤ d) (hi : head (some i))
    (x : ℝ) : 0 ≤ ownDensity i x := by
  have h := headData_of_index d (head_axis hd hi)
  unfold ownDensity
  exact indicator_nonneg (fun _ hx =>
    div_nonneg (h.axisDensity_nonneg hx) h.widthRatio_pos.le) _

theorem ownDensity_measurable (hd : 100000000 ≤ d) (hi : head (some i)) :
    Measurable (ownDensity i) := by
  have h := headData_of_index d (head_axis hd hi)
  exact (continuousOn_indicator_measurable
    (h.axisDensity_continuous.div_const _) measurableSet_Icc).comp
    (measurable_const.mul measurable_id)

theorem ownDensity_mem (hd : 100000000 ≤ d) (hi : head (some i))
    {ξ : Ambient d} (hx : ξ ∈ support (some i)) :
    Rows.sign i * ξ (axis i) ∈ Icc (lowerEdge (axis i)) 2.4 :=
  ⟨(support_signedCoord i ξ hx).1.le,((support_signedCoord i ξ hx).2 (head_first hd hi)).le⟩

def sampleDensity (hd : 100000000 ≤ d) (hi : head (some i)) (ω : Sample d)
    (z : HeadPoint) : ℝ :=
  ownDensity i (z (ownIndex hd hi)) *
    otherGauss (ownIndex hd hi) (headCoords hd (line hd (some i) ω).ρ) z

theorem sampleDensity_nonneg (hd : 100000000 ≤ d) (hi : head (some i))
    (ω : Sample d) (z : HeadPoint) : 0 ≤ sampleDensity hd hi ω z :=
  mul_nonneg (ownDensity_nonneg hd hi _) (otherGauss_pos _ _ _).le

theorem sampleDensity_measurable (hd : 100000000 ≤ d) (hi : head (some i)) :
    Measurable (Function.uncurry (sampleDensity hd hi)) := by
  have h := line_cont hd (some i)
  have hc := headCoords_continuous hd
  have hg := gaussDensity_continuous
  simp only [Function.uncurry_def,sampleDensity,otherGauss]
  apply Measurable.mul ((ownDensity_measurable hd hi).comp
    ((PiLp.continuous_apply 2 (fun _ : HeadIndex => ℝ) (ownIndex hd hi)).measurable.comp measurable_snd))
  apply Continuous.measurable
  apply continuous_finsetProd
  intro j _
  have hπ := PiLp.continuous_apply 2 (fun _ : HeadIndex => ℝ) j
  exact hg.comp ((hπ.comp continuous_snd).add (hπ.comp (hc.comp (h.comp continuous_fst))))

end StrictPolya.Rows
end
end

/-! ## Cost of a separated block with a common Fourier transform -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {K : Kernel d}
  {p q : Ambient d → ℝ} {g : Ambient d → ℂ} {b c m : ℝ}

/-- The full common kernel, with the two fixed support restrictions. -/
def pricedKernel (hd : 100000000 ≤ d) (i l : Index (4*d)) (g : Ambient d → ℂ)
    (K : Kernel d) : Kernel d :=
  restrictKernel (support i) (support l) (fun ξ η =>
    (((majorant hd).root ξ * (majorant hd).root η : ℝ) : ℂ) * (g (ξ-η) * K ξ η))

theorem majorant_root_sq (hd : 100000000 ≤ d) (ξ : Ambient d) :
    ((majorant hd).root ξ)^2 = rowMajorant ξ := Real.sq_sqrt (rowMajorant_nonneg _)

/-- Positive order for an arbitrary separated block, with the two squared
    endpoint costs combined additively. This applies to diagonal blocks too. -/
theorem Separated.fourier_cost_additive (h : Separated K p q) (hg : FourierCost g m)
    (hp : Mass hd i p b) (hq : Mass hd l q c) :
    KernelBound hd i l (pricedKernel hd i l g K) (phaseDensity d * m * ((b+c)/2)) := by
  have hr := (majorant hd).root.meas
  have hh := (hg.separated.mul h).weighted hr hr
  simp_rw [majorant_root_sq] at hh
  have H := hh.kernelBound_additive (hp.scale hg.nonneg).envelope (hq.scale hg.nonneg).envelope
  apply H.mono
  exact le_of_eq (by ring)

/-- The balanced form of the separated kernel bound. No weight on a row is
    evaluated outside its active support. -/
theorem Separated.fourier_cost (h : Separated K p q) (hg : FourierCost g m)
    (hp : Mass hd i p (b^2)) (hq : Mass hd l q (c^2)) (hb : 0 < b) (hc : 0 < c) :
    KernelBound hd i l (pricedKernel hd i l g K) (phaseDensity d * m * (b*c)) := by
  have ht := div_pos hc hb
  have hh := (h.balance ht).fourier_cost_additive hg (hp.scale ht.le)
    (hq.scale (inv_nonneg.mpr ht.le))
  apply hh.mono
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem Separated.fourier_cost_sq (h : Separated K p q) (hg : FourierCost g m)
    (hp : Mass hd i p b) (hq : Mass hd l q c) (hb : 0 < b) (hc : 0 < c) :
    KernelBound hd i l (pricedKernel hd i l g K)
      (phaseDensity d * m * (Real.sqrt b * Real.sqrt c)) := by
  exact h.fourier_cost hg (by rw [Real.sq_sqrt hb.le]; exact hp)
    (by rw [Real.sq_sqrt hc.le]; exact hq) (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr hc)

theorem pricedKernel_indicator (hd : 100000000 ≤ d) (i l : Index (4*d))
    (Ω : Set (Ambient d)) (u : Ambient d → Ambient d → ℝ) :
    pricedKernel hd i l (domainFourierIndicator Ω) (fun ξ η => u ξ η) =
      restrictKernel (support i) (support l) (rowKernel Ω (majorant hd) u) := by
  funext ξ η
  unfold pricedKernel restrictKernel rowKernel
  split
  · push_cast
    ring
  · rfl

end StrictPolya.Rows
end
end

/-! ## Balanced separated bounds, stable under sums and transposition -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {K L : Kernel d}
  {p q : Ambient d → ℝ} {b c m : ℝ}

/-- A factorization with equal upper bounds on the two weighted endpoint energies. -/
def SeparatedBound (hd : 100000000 ≤ d) (i l : Index (4*d)) (K : Kernel d) (c : ℝ) : Prop :=
  ∃ p q, Separated K p q ∧ Mass hd i p c ∧ Mass hd l q c

theorem Separated.balanced (h : Separated K p q) (hp : Mass hd i p (b^2))
    (hq : Mass hd l q (c^2)) (hb : 0 < b) (hc : 0 < c) :
    SeparatedBound hd i l K (b*c) := by
  have ht := div_pos hc hb
  exact ⟨_,_,h.balance ht,(hp.scale ht.le).mono (le_of_eq (by field_simp)),
    (hq.scale (inv_nonneg.mpr ht.le)).mono (le_of_eq (by field_simp))⟩

namespace SeparatedBound

theorem mono (h : SeparatedBound hd i l K b) (hbc : b ≤ c) :
    SeparatedBound hd i l K c := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,h,hp.mono hbc,hq.mono hbc⟩

theorem congr (h : SeparatedBound hd i l K b) (he : ∀ ξ η, K ξ η = L ξ η) :
    SeparatedBound hd i l L b := (show K = L from funext (fun ξ => funext (he ξ))) ▸ h

theorem neg (h : SeparatedBound hd i l K b) :
    SeparatedBound hd i l (fun ξ η => -K ξ η) b := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨_,_,h.neg,hp,hq⟩

theorem flip (h : SeparatedBound hd i l K b) :
    SeparatedBound hd l i (fun η ξ => conj (K ξ η)) b := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨_,_,h.flip,hq,hp⟩

theorem add (h : SeparatedBound hd i l K b) (g : SeparatedBound hd i l L c) :
    SeparatedBound hd i l (fun ξ η => K ξ η + L ξ η) (b+c) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,g,hr,hs⟩ := g
  exact ⟨_,_,h.add g,hp.add hr,hq.add hs⟩

theorem sub (h : SeparatedBound hd i l K b) (g : SeparatedBound hd i l L c) :
    SeparatedBound hd i l (fun ξ η => K ξ η - L ξ η) (b+c) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,g,hr,hs⟩ := g
  exact ⟨_,_,h.sub g,hp.add hr,hq.add hs⟩

theorem mul_unit (h : SeparatedBound hd i l K b)
    (g : Separated L (fun _ => 1) (fun _ => 1)) :
    SeparatedBound hd i l (fun ξ η => K ξ η * L ξ η) b := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,(h.mul g).mono (fun _ => (mul_one _).le) (fun _ => (mul_one _).le),hp,hq⟩

theorem zero : SeparatedBound hd i l (fun _ _ => 0) 0 :=
  ⟨_,_,Separated.zero,⟨integrable_zero _ _ _,by simp⟩,⟨integrable_zero _ _ _,by simp⟩⟩

theorem sum {α : Type*} {W : α → Kernel d} {a : α → ℝ}
    (s : Finset α) (h : ∀ j ∈ s, SeparatedBound hd i l (W j) (a j)) :
    SeparatedBound hd i l (fun ξ η => ∑ j ∈ s, W j ξ η) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (zero (hd:=hd) (i:=i) (l:=l))
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem priced (h : SeparatedBound hd i l K b) {g : Ambient d → ℂ} (hg : FourierCost g m) :
    KernelBound hd i l (pricedKernel hd i l g K) (phaseDensity d * m * b) := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  exact (h.fourier_cost_additive hg hp hq).mono (le_of_eq (by ring))

end SeparatedBound


end StrictPolya.Rows
end
end

/-! ## Coordinate domination at fixed residuals and fixed main parameters -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)}

def sampleWeight (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d) (ξ : Ambient d) : ℝ :=
  w hd u ω ξ * rowMajorant ξ / phaseDensity d

theorem sampleWeight_nonneg (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d)
    (ξ : Ambient d) : 0 ≤ sampleWeight hd u ω ξ :=
  div_nonneg (mul_nonneg (w_nonneg _ _ _ _) (rowMajorant_nonneg _)) (phaseDensity_nonneg _)

theorem sampleWeight_measurable (hd : 100000000 ≤ d) (u : Index (4*d)) :
    Measurable (fun p : Ambient d × Sample d => sampleWeight hd u p.2 p.1) :=
  ((w_sample_measurable hd u).mul ((rowMajorant_measurable d).comp measurable_fst)).div_const _

theorem rowDensity_mean (hd : 100000000 ≤ d) (u : Index (4*d)) (ξ : Ambient d) :
    (rowDensity hd u ξ : ℝ≥0∞) =
      ∫⁻ ω, ENNReal.ofReal (sampleWeight hd u ω ξ) ∂law d := by
  have hi : Integrable (fun ω => sampleWeight hd u ω ξ) (law d) :=
    ((w_sample_integrable hd u ξ).mul_const _).div_const _
  rw [ENNReal.coe_nnreal_eq,rowDensity_apply,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => sampleWeight_nonneg _ _ _ _)]
  simp only [sampleWeight,integral_div,integral_mul_const,wbar_apply]

theorem rowMeasure_lintegral (hd : 100000000 ≤ d) (u : Index (4*d))
    {p : Ambient d → ℝ} (hp : Measurable p) :
    (∫⁻ ξ, ENNReal.ofReal (p ξ) ∂rowMeasure hd u) =
      ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (sampleWeight hd u ω ξ) * ENNReal.ofReal (p ξ)
        ∂angularFrequencyMeasure d ∂law d := by
  rw [rowMeasure,lintegral_withDensity_eq_lintegral_mul _
    (rowDensity_measurable hd u).coe_nnreal_ennreal hp.ennreal_ofReal]
  simp only [Pi.mul_apply,rowDensity_mean]
  simp_rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_lintegral_swap
    (((sampleWeight_measurable hd u).ennreal_ofReal.mul
      ((hp.comp measurable_fst).ennreal_ofReal)).aemeasurable)

def sampleMeasure (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d) : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => ENNReal.ofReal (sampleWeight hd u ω ξ))

theorem sampleWeight_fixed (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d) :
    Measurable (sampleWeight hd u ω) :=
  (((w hd u ω).meas).mul (rowMajorant_measurable d)).div_const _

theorem sampleMeasure_support (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d) :
    ∀ᵐ ξ ∂sampleMeasure hd u ω, ξ ∈ support u := by
  rw [sampleMeasure,ae_withDensity_iff (sampleWeight_fixed hd u ω).ennreal_ofReal]
  filter_upwards with ξ
  intro hn
  by_contra h
  simp [sampleWeight,w_apply,h] at hn

theorem sampleMeasure_integrable (hd : 100000000 ≤ d) (u : Index (4*d)) (ω : Sample d) :
    Integrable (sampleWeight hd u ω) (angularFrequencyMeasure d) := by
  obtain ⟨c,hc⟩ := (w hd u ω).bound
  exact ((rowMajorant_integrable hd).bdd_mul (w hd u ω).meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hc)).div_const _

def ownRegion (hd : 100000000 ≤ d) (hi : head (some i)) : Set HeadPoint :=
  {z | Rows.sign i * z (ownIndex hd hi) ∈ Icc (lowerEdge (axis i)) 2.4}

theorem ownRegion_measurable (hd : 100000000 ≤ d) (hi : head (some i)) :
    MeasurableSet (ownRegion hd hi) :=
  measurableSet_Icc.preimage (measurable_const.mul
    (PiLp.continuous_apply 2 (fun _ : HeadIndex => ℝ) (ownIndex hd hi)).measurable)

theorem headTest (hd : 100000000 ≤ d) (hi : head (some i))
    {s : Set HeadPoint} (hs : MeasurableSet s) :
    AxisTest (ownIndex hd hi) (Rows.sign i) (lowerEdge (axis i))
      ((s ∩ ownRegion hd hi).indicator (fun _ => (1:ℝ))) := by
  exact ⟨sign_abs i,measurable_const.indicator (hs.inter (ownRegion_measurable hd hi)),
    fun z => by unfold indicator; split <;> simp,
    fun z h => (mem_of_indicator_ne_zero h).2⟩

theorem sampleMeasure_map (hd : 100000000 ≤ d) (hi : head (some i)) (ω : Sample d) :
    Measure.map (headCoords hd) (sampleMeasure hd (some i) ω) ≤
      volume.withDensity (fun z => ENNReal.ofReal (sampleDensity hd hi ω z)) := by
  let ρ := (line hd (some i) ω).ρ
  let t := shiftWidth d (axis i)
  let σ := Rows.sign i
  let a := ownIndex hd hi
  have h := headData_of_index d (head_axis hd hi)
  have hv := phaseDensity_pos (d := d) (by omega)
  have hδ : -0.00025 ≤ σ*ρ (axis i) := (line hd (some i) ω).residual_le.1
  rw [Measure.le_iff]
  intro s hs
  let g := (s ∩ ownRegion hd hi).indicator (fun _ => (1:ℝ))
  have hg := headTest hd hi hs
  have ht := hg.coordinate_domination h hd (by norm_num) (headEmbed hd)
    (headEmbed_injective hd) ρ hδ
  let f (ξ : Ambient d) := g (headCoords hd ξ) * headProfileMass ρ (axis i) σ t ξ
  let F (z : HeadPoint) := g z * (axisDensity t (σ*z a) / widthRatio t *
      otherGauss a (headCoords hd ρ) z)
  have hF : Integrable F := hg.integrable (f := fun x => axisDensity t x / widthRatio t)
    (h.axisDensity_continuous.div_const _).integrableOn_Icc (headCoords hd ρ)
  have hFe (z : HeadPoint) : F z = s.indicator (sampleDensity hd hi ω) z := by
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      by_cases h' : z ∈ ownRegion hd hi
      · unfold F g sampleDensity ownDensity
        rw [indicator_of_mem (show z ∈ s ∩ ownRegion hd hi from ⟨hz,h'⟩),indicator_of_mem (show Rows.sign i * z (ownIndex hd hi) ∈ Icc (lowerEdge (axis i)) 2.4 from h'),one_mul]
      · unfold F g sampleDensity ownDensity
        rw [indicator_of_notMem (show z ∉ s ∩ ownRegion hd hi from fun ht' => h' ht'.2),zero_mul,indicator_of_notMem (show Rows.sign i * z (ownIndex hd hi) ∉ Icc (lowerEdge (axis i)) 2.4 from h'),zero_mul]
    · unfold F g
      rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ s ∩ ownRegion hd hi from fun ht' => hz ht'.1),zero_mul]
  let r := (headCoords hd) ⁻¹' s
  have hr : MeasurableSet r := hs.preimage (headCoords_continuous hd).measurable
  have he (ξ : Ambient d) : r.indicator (sampleWeight hd (some i) ω) ξ ≤ f ξ / phaseDensity d := by
    by_cases hx : ξ ∈ r ∧ ξ ∈ support (some i)
    · rw [indicator_of_mem hx.1,sampleWeight,headWeight_eq hd hi ω hx.2]
      unfold f g
      rw [indicator_of_mem (show headCoords hd ξ ∈ s ∩ ownRegion hd hi from
        ⟨hx.1,ownDensity_mem hd hi hx.2⟩),one_mul]
    · have he₀ : r.indicator (sampleWeight hd (some i) ω) ξ = 0 := by
        by_cases hr' : ξ ∈ r
        · have hn : ξ ∉ support (some i) := fun hs' => hx ⟨hr',hs'⟩
          simp [indicator_of_mem hr',sampleWeight,w_apply,hn]
        · exact indicator_of_notMem hr' _
      rw [he₀]
      apply div_nonneg _ hv.le
      unfold f g indicator
      split
      · rename_i hx'
        exact mul_nonneg zero_le_one (h.headProfileMass_nonneg hδ hx'.2)
      · exact (zero_mul _).ge
  rw [Measure.map_apply (headCoords_continuous hd).measurable hs,
    sampleMeasure,withDensity_apply _ hr,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (sampleMeasure_integrable hd _ ω).integrableOn
      (Filter.Eventually.of_forall fun _ => sampleWeight_nonneg _ _ _ _)]
  have hFi : IntegrableOn (sampleDensity hd hi ω) s := by
    rw [← integrable_indicator_iff hs]
    exact hF.congr (Filter.Eventually.of_forall hFe)
  rw [← ofReal_integral_eq_lintegral_ofReal hFi
    (Filter.Eventually.of_forall fun _ => sampleDensity_nonneg _ _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_indicator hr,← integral_indicator hs]
  have ht' : Integrable f (angularFrequencyMeasure d) := ht.1
  apply (integral_mono ((sampleMeasure_integrable hd _ ω).indicator hr)
    (ht'.div_const _) he).trans
  rw [integral_div,div_le_iff₀ hv,mul_comm,← show F = _ from funext hFe]
  exact ht.2

end StrictPolya.Rows
end
end

/-! ## Averaging the independent principal displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers

theorem lintegral_distinct_product {α ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {e : α → ι} (he : Function.Injective e)
    (f : α → X → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (s : Finset α) :
    ∫⁻ y, ∏ j ∈ s, f j (y (e j)) ∂Measure.pi (fun _ : ι => μ) =
      ∏ j ∈ s, ∫⁻ b, f j b ∂μ := by
  have hm (t : Finset α) : Measurable (fun y : ι → X => ∏ j ∈ t, f j (y (e j))) :=
    Finset.measurable_fun_prod (f := fun j (y : ι → X) => f j (y (e j))) t
      fun j _ => (hf j).comp (measurable_pi_apply _)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hu := update_preserving (fun _ : ι => μ) (e k)
    rw [← hu.lintegral_comp (hm (insert k s)),lintegral_prod _]
    swap
    · exact ((hm (insert k s)).comp hu.measurable).aemeasurable
    have h (y : ι → X) (b : X) :
        (∏ j ∈ insert k s, f j (Function.update y (e k) b (e j))) =
          f k b * ∏ j ∈ s, f j (y (e j)) := by
      rw [Finset.prod_insert hk,Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (he.ne (show j ≠ k from fun h => hk (h ▸ hj)))]
    simp_rw [h,lintegral_mul_const _ (hf k)]
    rw [lintegral_const_mul _ (hm s),ih,Finset.prod_insert hk]

theorem gauss_average (t x : ℝ) :
    (∫⁻ b : Main, ENNReal.ofReal (gaussDensity (x + t*b.val)) ∂mainLaw) =
      ENNReal.ofReal (shiftAverage t gaussDensity x) := by
  let f (b : ℝ) := gaussDensity (x + t*b)
  have hc : Continuous (fun b : Main => f b.val) :=
    gaussDensity_continuous.comp
      (continuous_const.add (continuous_const.mul continuous_subtypeVal))
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := mainLaw)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun b => (gaussDensity_pos _).le),
    main_integral f,integral_shiftLaw]
  rfl

variable {d : ℕ} {i : Fin (4*d)}

theorem rowMeasure_head (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ} (hp : Measurable p) (hg : Measurable g)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ)) :
    (∫⁻ ξ, ENNReal.ofReal (p ξ) ∂rowMeasure hd (some i)) ≤
      ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (sampleDensity hd hi ω z) * ENNReal.ofReal (g z) ∂volume
        ∂law d := by
  rw [rowMeasure_lintegral hd _ hp]
  apply lintegral_mono
  intro ω
  have hm := (sampleDensity_measurable hd hi).comp
    ((measurable_const (a := ω)).prodMk (measurable_id (α := HeadPoint)))
  have hm' : Measurable (sampleDensity hd hi ω) := hm
  have h := lintegral_mono' (sampleMeasure_map hd hi ω)
    (le_refl (fun z => ENNReal.ofReal (g z)))
  rw [lintegral_map hg.ennreal_ofReal (headCoords_continuous hd).measurable,
    lintegral_withDensity_eq_lintegral_mul _ hm'.ennreal_ofReal hg.ennreal_ofReal] at h
  apply le_trans _ h
  have h' := lintegral_mono_ae ((sampleMeasure_support hd (some i) ω).mono fun ξ hx =>
    ENNReal.ofReal_le_ofReal (hle ξ hx))
  rw [sampleMeasure,lintegral_withDensity_eq_lintegral_mul _
    (sampleWeight_fixed hd _ ω).ennreal_ofReal hp.ennreal_ofReal] at h'
  exact h'


end StrictPolya.Rows
end
end

/-! ## Product density of the retained coordinates at fixed residuals -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)}

def residuals (hd : 100000000 ≤ d) (a : Triples d) (j : HeadIndex) : ℝ :=
  0.0005 * (average3 (a (headEmbed hd j)) - 1/2)

theorem residuals_bound (hd : 100000000 ≤ d) (a : Triples d) (j : HeadIndex) :
    |residuals hd a j| ≤ 0.00025 := by
  obtain ⟨h₁,h₂⟩ := average3_mem (a (headEmbed hd j))
  unfold residuals
  rw [abs_le]
  constructor <;> linarith

def shiftedGauss (t e x : ℝ) : ℝ := shiftAverage t gaussDensity (x + e)

theorem shiftedGauss_nonneg (t e x : ℝ) : 0 ≤ shiftedGauss t e x :=
  integral_nonneg fun _ => mul_nonneg (shiftDensity_nonneg _) (gaussDensity_pos _).le

def marginal (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) (x : ℝ) : ℝ :=
  if j = ownIndex hd hi then ownDensity i x else shiftedGauss (shiftWidth d j) (δ j) x

theorem marginal_nonneg (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) (x : ℝ) : 0 ≤ marginal hd hi δ j x := by
  unfold marginal
  split
  · exact ownDensity_nonneg hd hi _
  · exact shiftedGauss_nonneg _ _ _

def joint (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ) (z : HeadPoint) : ℝ :=
  ∏ j, marginal hd hi δ j (z j)

theorem joint_nonneg (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (z : HeadPoint) : 0 ≤ joint hd hi δ z :=
  Finset.prod_nonneg fun _ _ => marginal_nonneg hd hi δ _ _

theorem joint_eq (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (z : HeadPoint) : joint hd hi δ z =
      ownDensity i (z (ownIndex hd hi)) * ∏ j ∈ Finset.univ.erase (ownIndex hd hi),
        shiftedGauss (shiftWidth d j) (δ j) (z j) := by
  unfold joint
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (ownIndex hd hi))]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold marginal; rw [ite_eq_left rfl]
  · refine Finset.prod_congr rfl fun j hj => ?_
    exact ite_eq_right (Finset.mem_erase.mp hj).1

theorem other_axis_shift (hd : 100000000 ≤ d) (hi : head (some i)) (ω : Sample d)
    {j : HeadIndex} (hj : j ≠ ownIndex hd hi) :
    headCoords hd (line hd (some i) ω).ρ j =
      shiftWidth d j * (ω.2 (some (headEmbed hd j))).val + residuals hd ω.1 j := by
  have hji : headEmbed hd j ≠ axis i := (headEmbed_injective hd).ne hj
  change frequencyShift (Random.z (Random.set (some i) ω origin))
    (u (Random.set (some i) ω origin)) (headEmbed hd j) = _
  rw [u_set]
  simp only [frequencyShift,WithLp.ofLp_toLp,z_other i ω origin hji]
  rw [ite_eq_left (show (headEmbed hd j).val < 1500 from j.isLt)]
  rfl

theorem sampleDensity_mean (hd : 100000000 ≤ d) (hi : head (some i)) (a : Triples d)
    (z : HeadPoint) :
    (∫⁻ y, ENNReal.ofReal (sampleDensity hd hi (a,y) z)
      ∂Measure.pi (fun _ : Index d => mainLaw)) =
      ENNReal.ofReal (joint hd hi (residuals hd a) z) := by
  let δ := residuals hd a
  let e (j : HeadIndex) := some (headEmbed hd j)
  let J := Finset.univ.erase (ownIndex hd hi)
  let f (j : HeadIndex) (b : Main) :=
    ENNReal.ofReal (gaussDensity ((z j + δ j) + shiftWidth d j * b.val))
  have he : Function.Injective e := (Option.some_injective _).comp (headEmbed_injective hd)
  have hf (j : HeadIndex) : Measurable (f j) :=
    (gaussDensity_continuous.comp
      (continuous_const.add (continuous_const.mul continuous_subtypeVal))).measurable.ennreal_ofReal
  have h (y : Index d → Main) :
      ENNReal.ofReal (sampleDensity hd hi (a,y) z) =
        ENNReal.ofReal (ownDensity i (z (ownIndex hd hi))) * ∏ j ∈ J, f j (y (e j)) := by
    rw [sampleDensity,ENNReal.ofReal_mul (ownDensity_nonneg hd hi _),otherGauss,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (gaussDensity_pos _).le)]
    refine congrArg (fun c => ENNReal.ofReal (ownDensity i (z (ownIndex hd hi))) * c) ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [other_axis_shift hd hi _ (Finset.mem_erase.mp hj).1,add_comm (_ * _),← add_assoc]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_distinct_product mainLaw he f hf, joint_eq,
    ENNReal.ofReal_mul (ownDensity_nonneg hd hi _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => shiftedGauss_nonneg _ _ _)]
  refine congrArg (fun c => ENNReal.ofReal (ownDensity i (z (ownIndex hd hi))) * c) ?_
  exact Finset.prod_congr rfl (fun j _ => gauss_average (shiftWidth d j) (z j + δ j))


end StrictPolya.Rows
end
end
