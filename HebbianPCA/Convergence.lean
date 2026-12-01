import HebbianPCA.Equilibria
import HebbianPCA.WellPosed
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Point convergence implies convergence in distance to the principal equilibrium set. -/

open Filter Set
open scoped Topology

namespace HebbianPCA

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {k n : ℕ}

noncomputable def distanceToPrincipalEquilibria (τ : ℝ) (A : Weight n n) (c : ℝ)
    (s : State k n) : ℝ :=
  let toProduct := (WithLp.equiv 2 (State k n)).symm
  Metric.infDist (toProduct s) (toProduct '' principalEquilibria τ A c)

/-- Convergence in the Frobenius product distance to the principal equilibrium set. -/
def ApproachesPrincipalEquilibria (τ : ℝ) (A : Weight n n) (c : ℝ)
    (W : ℝ → Weight k n) (M : ℝ → Weight k k) : Prop :=
  (principalEquilibria τ A c : Set (State k n)).Nonempty ∧
    Tendsto (fun t => distanceToPrincipalEquilibria τ A c (W t, M t)) atTop (𝓝 0)

theorem ConvergesToPrincipalEquilibrium.approachesPrincipalEquilibria
    {τ : ℝ} {A : Weight n n} {c : ℝ} {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : ConvergesToPrincipalEquilibrium τ A c W M) : ApproachesPrincipalEquilibria τ A c W M := by
  obtain ⟨s, hs, hlim⟩ := h
  refine ⟨⟨s, hs⟩, ?_⟩
  let toProduct := (WithLp.equiv 2 (State k n)).symm
  have hContinuous : Continuous (distanceToPrincipalEquilibria (k := k) τ A c) :=
    (Metric.continuous_infDist_pt (toProduct '' principalEquilibria τ A c)).comp
      (WithLp.prod_continuous_equiv_symm _ _ _)
  have hZero : distanceToPrincipalEquilibria τ A c s = 0 :=
    Metric.infDist_zero_of_mem ⟨s, hs, rfl⟩
  rw [← hZero]
  exact hContinuous.continuousAt.tendsto.comp hlim

/-- The strict-timescale target formulated using distance to the equilibrium set. -/
def StrictTimescaleSetConvergence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    ForAlmostEverySolution (k := k) τ A (ApproachesPrincipalEquilibria τ A c)

/-- The paper's strict-timescale target, including existence and uniqueness for all initial states
in the domain, and almost-everywhere convergence in distance. -/
def PaperSetConvergenceTarget : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    GlobalExistenceAndUniqueness k τ A ∧
      ForAlmostEverySolution (k := k) τ A (ApproachesPrincipalEquilibria τ A c)

theorem StrictTimescaleConvergence.setConvergence (h : StrictTimescaleConvergence) :
    StrictTimescaleSetConvergence := by
  intro n k hk hkn A hA c hc τ hτ hhalf
  obtain ⟨Z, hZ, hconverges⟩ := h n k hk hkn A hA c hc τ hτ hhalf
  refine ⟨Z, hZ, ?_⟩
  intro x hx hM W M hsol hW₀ hM₀
  exact (hconverges x hx hM W M hsol hW₀ hM₀).approachesPrincipalEquilibria

/-- Global well-posedness closes the existence and uniqueness part of the paper
specification for every admissible initial state. -/
theorem paperSetConvergenceTarget_iff : PaperSetConvergenceTarget ↔ StrictTimescaleSetConvergence := by
  constructor
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    exact (h n k hk hkn A hA c hc τ hτ hhalf).2
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    exact ⟨globalExistenceAndUniqueness hτ hA.posSemidef k, h n k hk hkn A hA c hc τ hτ hhalf⟩

end HebbianPCA
