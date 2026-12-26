/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Spectrum
import Mathlib.Tactic

/-! # Approximation of an inclusive trial space from the inside

A strict increase of the energy makes the Rayleigh inequality open on
the unit sphere of the finite-dimensional low space. Compactness gives
one simultaneous approximation of a basis by smooth test functions.
The resulting trial space works for every sufficiently large truncation.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set Filter
open scoped ENNReal Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Approximate the inclusion of a finite-dimensional space by vectors
in a dense range, keeping a strict homogeneous inequality. -/
lemma approximate_basis {X W R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (i : X →ₗ[ℝ] W)
    {f : R → W} (hd : DenseRange f) {Q : W → ℝ} (hc : Continuous Q)
    (hq : ∀ (a : ℝ) w, Q (a • w) = a ^ 2 * Q w)
    (hi : ∀ x, x ≠ 0 → Q (i x) < 0) :
    ∃ g : Fin (Module.finrank ℝ X) → R, ∀ x, x ≠ 0 →
      Q (b.constr ℝ (fun k => f (g k)) x) < 0 := by
  let I := Fin (Module.finrank ℝ X)
  let y : I → W := fun k => i (b k)
  let eval : (I → W) × X → W := fun z => b.constr ℝ z.1 z.2
  have he : Continuous eval := by
    have heq : eval = fun z => ∑ k : I, b.coord k z.2 • z.1 k := by
      funext z
      simp only [eval, Module.Basis.constr_apply, Module.Basis.coord_apply]
      exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)
    rw [heq]
    exact continuous_finsetSum _ (fun k _ => ((b.coord k).continuous_of_finiteDimensional.comp
      continuous_snd).smul ((continuous_apply k).comp continuous_fst))
  have heval (x : X) : eval (y,x) = i x := by
    have h : b.constr ℝ y = i := by
      apply b.ext
      intro k
      rw [Module.Basis.constr_basis]
    exact DFunLike.congr_fun h x
  have hs : ∀ᶠ a in 𝓝 y, ∀ x ∈ Metric.sphere (0 : X) 1, Q (eval (a,x)) < 0 := by
    apply (isCompact_sphere (0 : X) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hx' : x ≠ 0 := by
      rintro rfl
      simp at hx
    apply (hc.comp he).continuousAt.eventually (gt_mem_nhds _)
    simpa only [Function.comp_apply, heval] using hi x hx'
  have hπ : DenseRange (Pi.map (fun _ : I => f)) := DenseRange.piMap (fun _ => hd)
  obtain ⟨g, hg⟩ := hπ.mem_nhds hs
  refine ⟨g, fun x hx => ?_⟩
  have hh := hg (‖x‖⁻¹ • x) (by rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm hx)
  change Q (b.constr ℝ (fun k => f (g k)) (‖x‖⁻¹ • x)) < 0 at hh
  rw [map_smul, hq] at hh
  exact lt_of_not_ge (fun h => hh.not_ge (mul_nonneg (sq_nonneg _) h))


variable {d : ℕ} {Ω : Set (Space d)} {E E' : ℝ}

/-- Signed energy on the product space. -/
def excess (E : ℝ) (u : JetL2 d) : ℝ :=
  (∑ i : Fin d, ‖u i.succ‖ ^ 2) - E * ‖u 0‖ ^ 2

lemma excess_continuous (E : ℝ) : Continuous (excess (d := d) E) := by
  unfold excess
  fun_prop

lemma excess_smul (E a : ℝ) (u : JetL2 d) : excess E (a • u) = a ^ 2 * excess E u := by
  simp only [excess, PiLp.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, ← Finset.mul_sum]
  ring

lemma smoothJet_mem_smaller {Δ : Set (Space d)} (u : smoothCore Ω)
    (hu : tsupport (u : Ambient d → ℝ) ⊆ Δ) : smoothJet Ω u ∈ dirichletGraph Δ := by
  let v : smoothCore Δ := ⟨u.val, u.property.1, u.property.2.1, hu⟩
  exact (smoothJet Δ).range.le_topologicalClosure (show smoothJet Ω u ∈ (smoothJet Δ).range from
    ⟨v, rfl⟩)

/-- An arbitrarily small energy increase allows one simultaneous interior
approximation for the entire inclusive spectral subspace. -/
theorem count_truncation (ho : IsOpen Ω) (hf : volume Ω < ⊤) (hE : E < E') :
    ∀ᶠ m : ℕ in atTop, count Ω E ≤ count (Ω ∩ Metric.ball 0 (m : ℝ)) E' := by
  obtain ⟨V, hV, hdim, hbound⟩ := exists_realDirichlet_inclusive_trial_space ho hf E
  let b := Module.finBasis ℝ V
  have strict (x : V) (hx : x ≠ 0) : excess E' x.val.val < 0 := by
    have hn : graphValue Ω x.val ≠ 0 := fun hz => hx (Subtype.ext
      (graphValue_injective Ω (hz.trans (map_zero _).symm)))
    have hm : 0 < ‖x.val.val 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
    exact sub_neg.mpr (lt_of_le_of_lt
      ((DirichletPolya.jet_inequality_iff ho.measurableSet _ _).mpr (hbound _ x.property))
      (mul_lt_mul_of_pos_right hE hm))
  obtain ⟨g, hg⟩ := approximate_basis b V.subtype (denseRange_smoothToGraph Ω)
    (Q := fun w => excess E' w.val) ((excess_continuous E').comp continuous_subtypeVal)
    (fun a w => excess_smul E' a w.val) strict
  let T : V →ₗ[ℝ] JetL2 d :=
    (dirichletGraph Ω).subtype.comp (b.constr ℝ fun i => smoothToGraph Ω (g i))
  have hneg (x : V) (hx : x ≠ 0) : excess E' (T x) < 0 := hg x hx
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra h
    have hh := hneg x h
    rw [hx] at hh
    simp [excess] at hh
  have hc : IsCompact (⋃ i, tsupport ((g i) : Ambient d → ℝ)) :=
    isCompact_iUnion fun i => (g i).property.2.1
  obtain ⟨R, _, hR⟩ := hc.isBounded.subset_ball_lt 0 0
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with m hm
  let Δ := Ω ∩ Metric.ball 0 (m : ℝ)
  have ho' : IsOpen Δ := ho.inter Metric.isOpen_ball
  have hf' : volume Δ < ⊤ := (measure_mono inter_subset_left).trans_lt hf
  have hs (i) : tsupport ((g i) : Ambient d → ℝ) ⊆ Δ :=
    subset_inter (g i).property.2.2 ((subset_iUnion _ i).trans
      (hR.trans (Metric.ball_subset_ball (hN.le.trans (Nat.cast_le.mpr hm)))))
  rw [count_eq ho hf, count_eq ho' hf', ← DirichletPolya.mem_trialLevels_iff ho' hf']
  refine ⟨T.range, ?_, Module.Finite.range T, ?_, ?_⟩
  · rw [DirichletPolya.formDomain_eq]
    rintro _ ⟨x, rfl⟩
    change (dirichletGraph Ω).subtype ((b.constr ℝ fun i => smoothToGraph Ω (g i)) x) ∈
      dirichletGraph Δ
    rw [Module.Basis.constr_apply_fintype, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (smoothJet_mem_smaller (g i) (hs i))
  · rw [LinearMap.finrank_range_of_inj hinj, hdim]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp [hx]
    exact (sub_neg.mp (hneg x hx)).le

end StrictPolya
end
end
