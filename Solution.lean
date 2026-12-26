/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya
import Mathlib.Tactic

/-! # The inclusive bound and the strict Dirichlet Pólya inequality -/

@[expose] public section
noncomputable section
namespace StrictPolya
open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The inclusive counting bound at every positive energy, with an explicit
one-percent correction for free heat loss. The domain may be empty. -/
theorem counting_bound (d : ℕ) (hd : 100000000 ≤ d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (hE : 0 < E) :
    (count Ω E : ℝ) ≤ omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d *
      (vol Ω - 1 / 100 * (vol Ω - heatContent Ω ((d : ℝ) / (8 * E)))) := by
  exact Closing.global_bound hd hf ho (by norm_num : (0 : ℝ) ≤ 1/100)
    (by norm_num) hE (fun hs hfin => Rows.short_bound hs hfin hd)

/-- The strict Dirichlet Pólya inequality for each positive index, with
eigenvalues repeated according to multiplicity. -/
theorem strict_polya (d : ℕ) (hd : 100000000 ≤ d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) (j : ℕ) (hj : 1 ≤ j) :
    4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) <
      eigenvalue Ω j := by
  exact Closing.strict hd hf ho hne j hj (counting_bound d hd Ω ho hf)

/-- The min–max levels are positive minima. Each inclusive count is finite
and agrees with counting the enumerated eigenvalues, also at a repeated root. -/
theorem spectral_data (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) :
    (∀ j : ℕ, 1 ≤ j → 0 < eigenvalue Ω j ∧ IsLeast (trialLevels Ω j) (eigenvalue Ω j)) ∧
    (∀ E : ℝ, {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.Finite ∧
      count Ω E = {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard) := by
  exact minmax_data d hd Ω ho hne hf

open Dirichlet

-- Use the same normed field and inner product instances on ℂ as the
-- statement module. The wider proof imports also supply a C*-algebra instance.
attribute [-instance] instCommCStarAlgebraComplex in
/-- The closed form gives a densely defined self-adjoint operator on complex
L²(Ω). Its shifted inverse is compact. It has a complete orthonormal
eigenbasis in nondecreasing order of energy with energies tending to infinity.
Every eigenvalue occurs as often as the complex dimension of its eigenspace. -/
theorem operator_spectrum (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) :
    let H := Lp ℂ 2 (volume.restrict Ω)
    let J := fun u : Jet d => LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 Ω (u 0)
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧ Dense (A.domain : Set H) ∧
      (∀ x g : H, (∃ v : A.domain, (v : H) = x ∧ A v = g) ↔
        ∃ u ∈ formDomain Ω, J u = x ∧ ∀ v ∈ formDomain Ω,
          (∑ i : Fin d, ⟪v i.succ,u i.succ⟫_ℂ) = ⟪J v,g⟫_ℂ) ∧
      (∃ R : H →L[ℂ] H, IsCompactOperator R ∧ ∀ x g : H,
        (∃ v : A.domain, (v : H) = x ∧ A v = g) ↔ R (x + g) = x) ∧
      Monotone (fun n : ℕ => eigenvalue Ω (n + 1)) ∧
      Filter.Tendsto (fun n : ℕ => eigenvalue Ω (n + 1)) Filter.atTop Filter.atTop ∧
      (∃ b : HilbertBasis ℕ ℂ H, ∀ n : ℕ, ∃ v : A.domain,
        (v : H) = b n ∧ A v = (eigenvalue Ω (n + 1) : ℂ) • b n) ∧
      ∀ s : ℝ, ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
        (∀ x : H, x ∈ V ↔ ∃ v : A.domain, (v : H) = x ∧ A v = (s : ℂ) • x) ∧
        {n : ℕ | eigenvalue Ω (n + 1) = s}.Finite ∧
        {n : ℕ | eigenvalue Ω (n + 1) = s}.ncard = Module.finrank ℂ V := by
  dsimp only
  obtain ⟨hmono,hlim,hbasis⟩ := ordered_basis ho hf hd hne
  refine ⟨laplacian ho,selfAdjoint ho,dense ho,graph_description ho,
    resolvent_graph ho hf,hmono,hlim,hbasis,fun s => ?_⟩
  obtain ⟨hV,hfin,hm⟩ := mode_multiplicity ho hd hne hf s
  exact ⟨(modeValue Ω s).range,hV,mode_range ho s,hfin,hm⟩

/-- The counting estimate written with positive eigenvalue indices and the
L² pairing of the indicator with its free heat evolution at time d/(8E). -/
theorem counting_bound_pairing (d : ℕ) (hd : 100000000 ≤ d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (hE : 0 < E) :
    let f := indicatorConstLp 2 ho.measurableSet hf.ne (1 : ℂ)
    let t : NNReal := ⟨(d : ℝ) / (8 * E),by positivity⟩
    ({j : ℕ | Ω.Nonempty ∧ 1 ≤ j ∧ eigenvalue Ω j ≤ E}.ncard : ℝ) ≤
      omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d *
        (vol Ω - 1 / 100 * (vol Ω - (⟪f,DirichletPolya.FreeHeat.evolution d t f⟫_ℂ).re)) := by
  let t : NNReal := ⟨(d : ℝ) / (8 * E),by positivity⟩
  have hp : 0 < (t : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < d)) (by positivity)
  have h := heatContent_eq_pairing ho hf t hp
  dsimp only at h ⊢
  rw [← h,Complex.ofReal_re,(count_positive_indices (by omega : 0 < d) ho hf E).2]
  exact counting_bound d hd Ω ho hf E hE

end StrictPolya
end
end
