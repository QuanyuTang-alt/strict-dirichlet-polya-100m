/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Strict Dirichlet Pólya inequality from dimension 100,000,000

We use the closed Dirichlet form on complex functions. The graph of smooth
test functions and their first derivatives is completed in the product L² norm.
The min–max principle counts the eigenvalues with multiplicities. Heat content
uses the Gaussian on the whole space, including for unbounded open sets.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open MeasureTheory
open scoped ContDiff ENNReal

/-- Euclidean space with Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The value and the d first partial derivatives of a zero extension. -/
abbrev Jet (d : ℕ) :=
  PiLp 2 (fun _ : Fin (d + 1) => Lp ℂ 2 (volume : Measure (Space d)))

/-- The closed form domain H¹₀(Ω), represented by the value and weak derivatives. -/
def formDomain {d : ℕ} (Ω : Set (Space d)) : Set (Jet d) :=
  closure {u | ∃ f : Space d → ℂ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    (⇑(u 0) =ᵐ[volume] f) ∧
    ∀ i : Fin d, ⇑(u i.succ) =ᵐ[volume] fun x =>
      fderiv ℝ f x (EuclideanSpace.single i 1)}

/-- Admissible energies for complex trial spaces of dimension at least j.
The form inequality is non-strict on the entire subspace. -/
def trialLevels {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : Set ℝ :=
  {E | ∃ V : Submodule ℂ (Jet d), (V : Set (Jet d)) ⊆ formDomain Ω ∧
    FiniteDimensional ℂ V ∧ j ≤ Module.finrank ℂ V ∧
    ∀ u ∈ V, (∑ i : Fin d, ‖u i.succ‖ ^ 2) ≤ E * ‖u 0‖ ^ 2}

/-- On a nonempty open set of finite measure in positive dimension,
the j-th Dirichlet eigenvalue for j ≥ 1, including multiplicities. -/
def eigenvalue {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : ℝ :=
  sInf (trialLevels Ω j)

/-- Inclusive count, written in terms of admissibility so the empty set has count zero.
Index n in the set corresponds to the eigenvalue with index n + 1. -/
def count {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℕ :=
  {n : ℕ | E ∈ trialLevels Ω (n + 1)}.ncard

/-- Lebesgue volume regarded as a real number for sets of finite measure. -/
def vol {d : ℕ} (Ω : Set (Space d)) : ℝ := (volume Ω).toReal

/-- Volume of the unit Euclidean ball. -/
def omega (d : ℕ) : ℝ := vol (Metric.ball (0 : Space d) 1)

/-- Kernel of free heat evolution at time t > 0. -/
def gaussian {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- For measurable Ω of finite measure and t > 0, the L² pairing of the
indicator of Ω with its free heat evolution on the whole space. -/
def heatContent {d : ℕ} (Ω : Set (Space d)) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∫ y in Ω, gaussian t (x - y)

/-- The inclusive counting bound at every positive energy, with an explicit
one-percent correction for free heat loss. The domain may be empty. -/
theorem counting_bound (d : ℕ) (hd : 100000000 ≤ d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (hE : 0 < E) :
    (count Ω E : ℝ) ≤ omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d *
      (vol Ω - 1 / 100 * (vol Ω - heatContent Ω ((d : ℝ) / (8 * E)))) := by
  sorry

/-- The strict Dirichlet Pólya inequality for each positive index, with
eigenvalues repeated according to multiplicity. -/
theorem strict_polya (d : ℕ) (hd : 100000000 ≤ d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) (j : ℕ) (hj : 1 ≤ j) :
    4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) <
      eigenvalue Ω j := by
  sorry

/-- The min–max levels are positive minima. Each inclusive count is finite
and agrees with counting the enumerated eigenvalues, also at a repeated root. -/
theorem spectral_data (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) :
    (∀ j : ℕ, 1 ≤ j → 0 < eigenvalue Ω j ∧ IsLeast (trialLevels Ω j) (eigenvalue Ω j)) ∧
    (∀ E : ℝ, {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.Finite ∧
      count Ω E = {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard) := by
  sorry

open scoped InnerProductSpace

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
  sorry

end StrictPolya
end
end
