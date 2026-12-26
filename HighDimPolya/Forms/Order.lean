/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Spectrum
import Mathlib.Tactic

/-! # Spectral ordering and passage to strictness -/

/-! ## Infinite dimensionality of real L² on a nonempty open set -/

public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Function
open scoped InnerProductSpace

/-- Disjoint nonempty open subsets give infinitely many orthonormal indicators. -/
theorem domainL2_not_finite {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) : ¬ Module.Finite ℝ (DomainL2 Ω) := by
  have hdim : 0 < Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨x, hx⟩ := hΩ
  have hinf : Ω.Infinite := infinite_of_mem_nhds x (ho.mem_nhds hx)
  let : Infinite Ω := hinf.to_subtype
  obtain ⟨U, hUi, hUo, hdU⟩ := exists_seq_infinite_isOpen_pairwise_disjoint Ω
  let S (n : ℕ) : Set (Ambient d) := Subtype.val '' U n
  have hSo (n : ℕ) : IsOpen (S n) := ho.isOpenMap_subtypeVal (U n) (hUo n)
  have hsub (n : ℕ) : S n ⊆ Ω := by rintro _ ⟨y, _, rfl⟩; exact y.property
  let μ : Measure (Ambient d) := volume.restrict Ω
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  have hpos (n : ℕ) : 0 < μ (S n) := by
    rw [show μ (S n) = volume (S n) by
      rw [show μ = volume.restrict Ω from rfl, Measure.restrict_apply (hSo n).measurableSet,
        inter_eq_left.mpr (hsub n)]]
    exact (hSo n).measure_pos volume ((hUi n).nonempty.image Subtype.val)
  let f (n : ℕ) : DomainL2 Ω :=
    indicatorConstLp 2 (hSo n).measurableSet (measure_ne_top μ (S n)) (1 : ℝ)
  have hinner (i j : ℕ) : ⟪f i, f j⟫_ℝ = μ.real (S i ∩ S j) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hSo i).measurableSet
      (hSo j).measurableSet (measure_ne_top μ _) (measure_ne_top μ _)
  have hn (i : ℕ) : f i ≠ 0 := by
    intro hi
    have h := hinner i i
    rw [hi, inner_zero_left, inter_self] at h
    exact (ENNReal.toReal_pos (hpos i).ne' (measure_ne_top μ _)).ne' h.symm
  let e (i : ℕ) : DomainL2 Ω := ‖f i‖⁻¹ • f i
  have he : Orthonormal ℝ e := by
    constructor
    · intro i
      exact norm_smul_inv_norm (𝕜 := ℝ) (hn i)
    · intro i j hij
      have hD : Disjoint (S i) (S j) := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have hab : b = a := Subtype.ext hba
        subst b
        exact Set.disjoint_left.mp (hdU hij) ha hb
      change ⟪‖f i‖⁻¹ • f i, ‖f j‖⁻¹ • f j⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, hinner, hD.inter_eq, measureReal_empty,
        mul_zero, mul_zero]
  intro hfinite
  let : Module.Finite ℝ (DomainL2 Ω) := hfinite
  let n := Module.finrank ℝ (DomainL2 Ω) + 1
  have he' := he.comp (fun i : Fin n => i.val) Fin.val_injective
  have h := he'.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

/-- There are infinitely many genuine modes, counting multiplicity. -/
theorem dirichletMode_infinite {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) : Infinite (DirichletMode Ω) := by
  classical
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Fintype (DirichletMode Ω) := Fintype.ofFinite _
  let b := (realDirichletEigenbasis ho hf).toOrthonormalBasis.toBasis
  exact domainL2_not_finite hd ho hΩ hf (Module.Finite.of_basis b)

end HighDimPolya

end
end

/-! ## Enumeration of a linear order with finite initial segments -/

public section
noncomputable section
namespace HighDimPolya
open Set

variable {ι : Type*} [LinearOrder ι]

/-- Rank counts the strict predecessors of an element. -/
theorem initialRank_strictMono (hfin : ∀ i : ι, (Iio i).Finite) :
    StrictMono (fun i : ι => (Iio i).ncard) :=
  fun _ j hij => Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hij) (hfin j)

/-- Every smaller natural rank occurs below an element of the given rank. -/
theorem initialRank_image_Iio (hfin : ∀ i : ι, (Iio i).Finite) (i : ι) :
    (fun j : ι => (Iio j).ncard) '' Iio i = Iio (Iio i).ncard := by
  let r (j : ι) := (Iio j).ncard
  have hm : StrictMono r := initialRank_strictMono hfin
  change r '' Iio i = Iio (r i)
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_lt_nat _)
  · rintro _ ⟨j, hj, rfl⟩
    exact hm hj
  · rw [Set.ncard_image_of_injective _ hm.injective, Set.ncard_Iio_nat]

/-- An infinite linear order all of whose strict initial segments are finite
is order isomorphic to the natural numbers. -/
def orderIsoNatOfFiniteInitial [Infinite ι] (hfin : ∀ i : ι, (Iio i).Finite) : ι ≃o ℕ := by
  let r (j : ι) := (Iio j).ncard
  have hm : StrictMono r := initialRank_strictMono hfin
  have hu : (range r).Infinite := Set.infinite_range_of_injective hm.injective
  refine StrictMono.orderIsoOfSurjective r hm ?_
  intro n
  have hlarge : ∃ i, n < r i := by
    by_contra hn
    apply hu
    refine (Set.finite_le_nat n).subset ?_
    rintro _ ⟨i, rfl⟩
    exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  obtain ⟨i, hni⟩ := hlarge
  have hmem : n ∈ r '' Iio i := (initialRank_image_Iio hfin i).symm ▸ hni
  obtain ⟨j, _, hj⟩ := hmem
  exact ⟨j, hj⟩

end HighDimPolya

end
end

/-! ## Ordering the Dirichlet modes without discarding multiplicities -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter

/-- Break ties by the finite basis index, not by any geometric property of the vector. -/
def dirichletModeOrderKey {d : ℕ} {Ω : Set (Ambient d)} (i : DirichletMode Ω) : ℝ ×ₗ ℕ :=
  toLex (i.energy, i.2.val)

lemma dirichletModeOrderKey_injective {d : ℕ} (Ω : Set (Ambient d)) :
    Function.Injective (dirichletModeOrderKey (Ω := Ω)) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ hij
  have hh : (s.val⁻¹ - 1, i.val) = (t.val⁻¹ - 1, j.val) := toLex.injective hij
  have henergy := congrArg Prod.fst hh
  change s.val⁻¹ - 1 = t.val⁻¹ - 1 at henergy
  have hst : s = t := Subtype.ext (inv_injective (sub_left_injective henergy))
  subst t
  have hval : i.val = j.val := congrArg Prod.snd hh
  cases Fin.ext hval
  rfl

instance dirichletModeLinearOrder {d : ℕ} (Ω : Set (Ambient d)) : LinearOrder (DirichletMode Ω) :=
  LinearOrder.lift' dirichletModeOrderKey (dirichletModeOrderKey_injective Ω)

lemma dirichletMode_energy_mono {d : ℕ} (Ω : Set (Ambient d)) :
    Monotone (DirichletMode.energy (Ω := Ω)) := by
  intro i j hij
  change dirichletModeOrderKey i ≤ dirichletModeOrderKey j at hij
  exact (Prod.Lex.toLex_le_toLex'.mp hij).1

/-- The infinite-dimensional case of the spectral ordering; each basis index is retained. -/
def orderedDirichletModes {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    [Infinite (DirichletMode Ω)] : ℕ ≃o DirichletMode Ω :=
  (orderIsoNatOfFiniteInitial (fun i : DirichletMode Ω =>
    (finite_dirichletMode_le ho hf i.energy).subset
      (fun _ hj => dirichletMode_energy_mono Ω hj.le))).symm

/-- For any ordered enumeration of all modes, its energies diverge to infinity. -/
theorem tendsto_dirichletMode_energy_of_equiv {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (e : ℕ ≃ DirichletMode Ω) :
    Tendsto (fun n => (e n).energy) atTop atTop := by
  refine tendsto_atTop.2 (fun E => ?_)
  have hfin : {n : ℕ | (e n).energy ≤ E}.Finite :=
    (finite_dirichletMode_le ho hf E).preimage e.injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact eventually_atTop.2 ⟨M + 1, fun n hn =>
    (lt_of_not_ge (fun he => Nat.not_succ_le_self M (hn.trans (hM he)))).le⟩

/-- The threshold count is unchanged by enumeration and preserves equality at the threshold. -/
theorem realDirichletCount_eq_inclusiveIndexCount {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (e : ℕ ≃ DirichletMode Ω) (E : ℝ) :
    realDirichletCount ho hf E = inclusiveIndexCount (fun n => (e n).energy)
      (tendsto_dirichletMode_energy_of_equiv ho hf e) E := by
  let t : Set (DirichletMode Ω) := {i | i.energy ≤ E}
  let s : Set ℕ := {n | (e n).energy ≤ E}
  have h : e '' s = t := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hn
    · intro hx
      exact ⟨e.symm x, by change (e (e.symm x)).energy ≤ E; rwa [e.apply_symm_apply], e.apply_symm_apply x⟩
  have hc := Set.ncard_image_of_injective s e.injective
  rw [h] at hc
  change t.ncard = (finite_inclusiveIndexSet _ (tendsto_dirichletMode_energy_of_equiv ho hf e) E).toFinset.card
  rw [hc]
  exact Set.ncard_eq_toFinset_card s _

/-- The ordered mode enumeration, constructed on every nonempty open
finite-volume set in positive dimension, with no finiteness or spectral assumption. -/
def dirichletModeEnumeration {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) : ℕ ≃o DirichletMode Ω := by
  letI := dirichletMode_infinite hd ho hΩ hf
  exact orderedDirichletModes ho hf

/-- Ordered real Dirichlet eigenvalues; index zero denotes the first eigenvalue. -/
def realDirichletEigenvalue {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) (n : ℕ) : ℝ :=
  (dirichletModeEnumeration hd ho hΩ hf n).energy

theorem realDirichletEigenvalue_monotone {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) :
    Monotone (realDirichletEigenvalue hd ho hΩ hf) :=
  (dirichletMode_energy_mono Ω).comp (dirichletModeEnumeration hd ho hΩ hf).monotone

theorem realDirichletEigenvalue_tendsto {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) :
    Tendsto (realDirichletEigenvalue hd ho hΩ hf) atTop atTop :=
  tendsto_dirichletMode_energy_of_equiv ho hf (dirichletModeEnumeration hd ho hΩ hf).toEquiv

theorem realDirichletCount_ge_iff {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hΩ : Ω.Nonempty) (hf : volume Ω < ⊤) (n : ℕ) (E : ℝ) :
    n + 1 ≤ realDirichletCount ho hf E ↔ realDirichletEigenvalue hd ho hΩ hf n ≤ E := by
  rw [realDirichletCount_eq_inclusiveIndexCount ho hf
    (dirichletModeEnumeration hd ho hΩ hf).toEquiv E]
  exact inclusiveIndexCount_ge_iff _ (realDirichletEigenvalue_tendsto hd ho hΩ hf)
    (realDirichletEigenvalue_monotone hd ho hΩ hf) n E

end HighDimPolya

end
end

/-! ## Exact endpoint implication for the separate strict Pólya corollary

The final proof applies this implication at c = 1/2.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma realDirichlet_index_strict_of_count {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (n : ℕ)
    (hcount : (realDirichletCount ho hf (indexEnergy Ω n):ℝ) ≤
      (1-(1/2:ℝ)*heatDeficit Ω (indexEnergy Ω n))*weylTerm Ω (indexEnergy Ω n)) :
    indexEnergy Ω n < realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf n := by
  have ha := (heatDeficit_bounds hd ho.measurableSet hp hf (indexEnergy_pos n hp hf)).1
  have hh := indexEnergy_lt_of_inclusiveEstimate hd hp hf
    (realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf)
    (realDirichletEigenvalue_tendsto hd ho (nonempty_of_measure_ne_zero hp.ne') hf)
    (realDirichletEigenvalue_monotone hd ho (nonempty_of_measure_ne_zero hp.ne') hf) n
    (by norm_num : (0:ℝ) < 1/2) ha
  apply hh
  have he := realDirichletCount_eq_inclusiveIndexCount ho hf
    (dirichletModeEnumeration hd ho (nonempty_of_measure_ne_zero hp.ne') hf).toEquiv (indexEnergy Ω n)
  change realDirichletCount ho hf (indexEnergy Ω n) = inclusiveIndexCount
    (realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf)
      (realDirichletEigenvalue_tendsto hd ho (nonempty_of_measure_ne_zero hp.ne') hf) (indexEnergy Ω n) at he
  rwa [← he]

lemma realDirichlet_strict_of_all_counts {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hcount : ∀ E : ℝ, 0 < E → (realDirichletCount ho hf E:ℝ) ≤
      (1-(1/2:ℝ)*heatDeficit Ω E)*weylTerm Ω E) :
    ∀ j : ℕ, 1 ≤ j → 4*Real.pi^2*((j:ℝ)/(unitBallVolume d*realVolume Ω))^(2/(d:ℝ)) <
      realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf (j-1) := by
  intro j hj
  have hh := realDirichlet_index_strict_of_count hd ho hp hf (j-1)
    (hcount (indexEnergy Ω (j-1)) (indexEnergy_pos _ hp hf))
  have he : j-1+1=j := by omega
  simpa only [indexEnergy, he, mul_pow, show (2:ℝ)^2=4 by norm_num] using hh

/-- Uniform-threshold implication, matching the new manuscript's c=1/2
corollary proof. -/
lemma exists_strict_threshold_of_half_counting
    (hmain : ∃ D : ℕ, ∀ d ≥ D, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      ∀ _hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤, ∀ E : ℝ, 0 < E →
        (realDirichletCount ho hf E:ℝ) ≤ (1-(1/2:ℝ)*heatDeficit Ω E)*weylTerm Ω E) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      ∀ hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤, ∀ j : ℕ, 1 ≤ j →
        4*Real.pi^2*((j:ℝ)/(unitBallVolume d*realVolume Ω))^(2/(d:ℝ)) <
          realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf (j-1) := by
  obtain ⟨D, hD⟩ := hmain
  refine ⟨max D 1, fun d hd hdim Ω ho hp hf => ?_⟩
  apply realDirichlet_strict_of_all_counts hdim ho hp hf
  exact hD d ((le_max_left D 1).trans hd) Ω ho hp hf

end HighDimPolya

end
end
