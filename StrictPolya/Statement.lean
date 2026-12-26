/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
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

end StrictPolya
end
end
