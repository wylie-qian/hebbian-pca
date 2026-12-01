import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-! The matrix ODE and the point-convergence target for the strict timescale range. -/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

abbrev Weight (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ
abbrev State (k n : ℕ) := Weight k n × Weight k k

/-- Locations of the independent upper-triangular entries of a symmetric matrix. -/
abbrev UpperTriangular (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}

/-- Coordinates with product Lebesgue measure, including each symmetric entry once. -/
abbrev InitialCoordinates (k n : ℕ) := (Fin k → Fin n → ℝ) × (UpperTriangular k → ℝ)

def symOf (u : UpperTriangular k → ℝ) : Weight k k :=
  Matrix.of fun i j => if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩

theorem symOf_isSymm (u : UpperTriangular k → ℝ) : (symOf u).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symOf, Matrix.transpose_apply, h.le, not_le_of_gt h]
  · rfl
  · simp [symOf, Matrix.transpose_apply, h.le, not_le_of_gt h]

theorem symOf_restrict_upper {M : Weight k k} (hM : M.IsSymm) :
    symOf (fun ij => M ij.1.1 ij.1.2) = M := by
  ext i j
  by_cases h : i ≤ j
  · simp [symOf, h]
  · simpa [symOf, h] using congrArg (fun X : Weight k k => X i j) hM.eq

noncomputable def filters (W : Weight k n) (M : Weight k k) : Weight k n := M⁻¹ * W

noncomputable def rhsW (A : Weight n n) (W : Weight k n) (M : Weight k k) : Weight k n :=
  (2 : ℝ) • (filters W M * A - W)

noncomputable def rhsM (τ : ℝ) (A : Weight n n) (W : Weight k n) (M : Weight k k) :
    Weight k k :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)

/-- A solution on the whole nonnegative time axis, with a right derivative at zero. -/
def IsSolution (τ : ℝ) (A : Weight n n) (W : ℝ → Weight k n) (M : ℝ → Weight k k) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), (M t).PosDef ∧
    (∀ i j, HasDerivWithinAt (fun s => W s i j) (rhsW A (W t) (M t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => M s i j) (rhsM τ A (W t) (M t) i j) (Ici 0) t)

/-- Entrywise derivatives agree with derivatives in the finite product of scalar coordinates. -/
theorem isSolution_iff_product_derivatives (τ : ℝ) (A : Weight n n)
    (W : ℝ → Weight k n) (M : ℝ → Weight k k) :
    IsSolution τ A W M ↔ ∀ t ∈ Ici (0 : ℝ), (M t).PosDef ∧
      HasDerivWithinAt (fun s i j => W s i j) (fun i j => rhsW A (W t) (M t) i j) (Ici 0) t ∧
      HasDerivWithinAt (fun s i j => M s i j) (fun i j => rhsM τ A (W t) (M t) i j) (Ici 0) t := by
  simp only [IsSolution, hasDerivWithinAt_pi]

/-- Sum of the eigenspaces with eigenvalue strictly above the cutoff. -/
noncomputable def topSpace (A : Weight n n) (c : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ a : Ioi c, Module.End.eigenspace (Matrix.toLin' A) a.1

theorem topSpace_eq_iSup (A : Weight n n) (c : ℝ) :
    topSpace A c = ⨆ (a : ℝ) (_ : c < a), Module.End.eigenspace (Matrix.toLin' A) a :=
  iSup_subtype

def IsEquilibrium (τ : ℝ) (A : Weight n n) (s : State k n) : Prop :=
  s.2.PosDef ∧ rhsW A s.1 s.2 = 0 ∧ rhsM τ A s.1 s.2 = 0

/-- Equilibria whose orthonormal filters span the subspace selected by `c`. -/
def principalEquilibria (τ : ℝ) (A : Weight n n) (c : ℝ) : Set (State k n) :=
  {s | IsEquilibrium τ A s ∧
    filters s.1 s.2 * (filters s.1 s.2)ᵀ = 1 ∧
    Submodule.span ℝ (range fun i => filters s.1 s.2 i) = topSpace A c}

/-- The whole solution has a limit that belongs to the principal equilibrium set. -/
def ConvergesToPrincipalEquilibrium (τ : ℝ) (A : Weight n n) (c : ℝ)
    (W : ℝ → Weight k n) (M : ℝ → Weight k k) : Prop :=
  ∃ s ∈ principalEquilibria τ A c, Tendsto (fun t => (W t, M t)) atTop (𝓝 s)

/-- A property of every solution outside one Lebesgue-null set of initial coordinates. -/
def ForAlmostEverySolution (τ : ℝ) (A : Weight n n)
    (P : (ℝ → Weight k n) → (ℝ → Weight k k) → Prop) : Prop :=
  ∃ Z : Set (InitialCoordinates k n), volume Z = 0 ∧
    ∀ x ∉ Z, (symOf x.2).PosDef →
    ∀ (W : ℝ → Weight k n) (M : ℝ → Weight k k),
      IsSolution τ A W M → W 0 = Matrix.of x.1 → M 0 = symOf x.2 → P W M

/-- Every admissible initialization has a solution, unique on nonnegative times. -/
def GlobalExistenceAndUniqueness (k : ℕ) (τ : ℝ) (A : Weight n n) : Prop :=
  ∀ x : InitialCoordinates k n, (symOf x.2).PosDef →
    ∃ (W : ℝ → Weight k n) (M : ℝ → Weight k k),
      IsSolution τ A W M ∧ W 0 = Matrix.of x.1 ∧ M 0 = symOf x.2 ∧
      ∀ (U : ℝ → Weight k n) (N : ℝ → Weight k k),
        IsSolution τ A U N → U 0 = Matrix.of x.1 → N 0 = symOf x.2 →
        ∀ t ∈ Ici (0 : ℝ), (U t, N t) = (W t, M t)

/-- The point-convergence target specialized to `0 < τ < 1 / 2`. -/
def StrictTimescaleConvergence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c)

/-- The leaderboard's point-convergence target, including the endpoint `τ = 1 / 2`. -/
def LeaderboardPointTarget : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c)

end HebbianPCA
