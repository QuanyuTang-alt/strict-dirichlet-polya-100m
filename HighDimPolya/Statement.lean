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

/-! # The Dirichlet Pólya inequality in sufficiently high dimension

We use the closed Dirichlet form on a finite-volume open subset of Euclidean
space. Recording values and first derivatives in one product of L² spaces
makes the boundary condition precise even for unbounded or irregular sets.
The min–max definition below counts multiplicities. Its agreement with the
eigenvalues of the Dirichlet operator is proved in the solution.
-/

@[expose] public section
noncomputable section
namespace DirichletPolya
open MeasureTheory
open scoped ENNReal ContDiff

/-- Euclidean d-space with the standard inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One whole-space L² slot for the zero-extended function, followed by d
whole-space L² slots for its weak partial derivatives. -/
abbrev Jet (d : ℕ) :=
  PiLp 2 (fun _ : Fin (d + 1) => Lp ℝ 2 (volume : Measure (Space d)))

/-- The graph realization of H¹₀(Ω), obtained by completing smooth compactly
supported functions in the norm squared equal to mass plus Dirichlet energy. -/
def formDomain {d : ℕ} (Ω : Set (Space d)) : Set (Jet d) :=
  closure {u | ∃ f : Space d → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    (⇑(u 0) =ᵐ[volume] f) ∧
    ∀ i : Fin d, ⇑(u i.succ) =ᵐ[volume] fun x =>
      fderiv ℝ f x (EuclideanSpace.single i 1)}

/-- Energies E for which a finite-dimensional real subspace of H¹₀(Ω)
of dimension at least j satisfies the Rayleigh bound at E on every vector. -/
def trialLevels {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : Set ℝ :=
  {E | ∃ V : Submodule ℝ (Jet d), (V : Set (Jet d)) ⊆ formDomain Ω ∧
    FiniteDimensional ℝ V ∧ j ≤ Module.finrank ℝ V ∧
    ∀ u ∈ V, (∑ i : Fin d, ‖u i.succ‖ ^ 2) ≤ E * ‖u 0‖ ^ 2}

/-- The j-th Dirichlet eigenvalue, in increasing order with repetitions,
given by the Courant–Fischer formula for j ≥ 1. -/
def eigenvalue {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : ℝ :=
  sInf (trialLevels Ω j)

/-- The inclusive count N(E). Index n enumerates the eigenvalue at j = n + 1. -/
def countingFunction {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℕ :=
  {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard

/-- Lebesgue volume V of the open set, as a real number. -/
def vol {d : ℕ} (Ω : Set (Space d)) : ℝ := (volume Ω).toReal

/-- Lebesgue volume ω_d of the open Euclidean unit ball. -/
def omega (d : ℕ) : ℝ := vol (Metric.ball (0 : Space d) 1)

/-- The Weyl term W(E) with angular-frequency normalization. -/
def weyl {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℝ :=
  vol Ω * omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d

/-- The free Euclidean heat kernel at time t > 0. -/
def gaussian {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- Normalized loss α_E of the free heat content of Ω at time d/(8E). -/
def alpha {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℝ :=
  1 - (∫ x in Ω, ∫ y in Ω, gaussian ((d : ℝ) / (8 * E)) (x - y)) / vol Ω

end DirichletPolya
