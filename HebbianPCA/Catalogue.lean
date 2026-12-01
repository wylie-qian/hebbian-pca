import HebbianPCA.Model

/-! The catalogue declaration is recorded as a proposition, using its own helper definitions.
The source text is frozen in `sources/leaderboard-module.lean.txt`. -/

namespace HebbianPCA.Catalogue

open Matrix Filter Topology MeasureTheory

/-- Upper-triangular positions `(i, j)` with `i ≤ j`, which parametrize symmetric `k×k`
matrices. -/
abbrev UT (k : ℕ) : Type := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- The symmetric matrix whose upper-triangular entries are `u`. -/
def symOf {k : ℕ} (u : UT k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (le_total i j).resolve_left h⟩

/-- The sum of the eigenspaces of `A` for eigenvalues above `c`; when it has dimension `k`, it
is the subspace spanned by the top `k` eigenvectors of `A`. -/
noncomputable def topSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ (μ : ℝ) (_ : c < μ), Module.End.eigenspace (Matrix.toLin' A) μ

/-- `dW/dt`, from `(1/2)·dW/dt = M⁻¹WA − W`. -/
noncomputable def rhsW {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (2 : ℝ) • (M⁻¹ * W * A - W)

/-- `dM/dt`, from `τ·dM/dt = M⁻¹WAWᵀM⁻¹ − M`. -/
noncomputable def rhsM {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)

/-- `(W, M)` solves the network dynamics on `[0, ∞)` with time constant `τ`: `M(t)` is symmetric
positive definite for `t ≥ 0`, and `W`, `M` have the derivatives the two equations prescribe
(within `[0, ∞)`, so one-sided at `t = 0`). -/
def IsSolution {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (Matrix.of (M t)).PosDef ∧
    HasDerivWithinAt W (Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t ∧
    HasDerivWithinAt M (Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t

def Statement : Prop :=
    ∀ n k : ℕ, 1 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c

/-- Equivalence checks the ordering of the null-set and solution quantifiers, the nonnegative
axis derivatives, the spectral threshold, and convergence to a single stationary pair. -/
theorem statement_iff_leaderboardPointTarget : Statement ↔ HebbianPCA.LeaderboardPointTarget := by
  have hspace {n : ℕ} (A : Weight n n) (c : ℝ) :
      topSpace A c = HebbianPCA.topSpace A c := (HebbianPCA.topSpace_eq_iSup A c).symm
  have hsol {n k : ℕ} (τ : ℝ) (A : Weight n n)
      (W : ℝ → Weight k n) (M : ℝ → Weight k k) :
      IsSolution τ A W M ↔ HebbianPCA.IsSolution τ A W M :=
    (HebbianPCA.isSolution_iff_product_derivatives τ A W M).symm
  constructor
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    obtain ⟨Z, hZ, hmain⟩ := h n k hk hkn A hA c (by rw [hspace]; exact hc) τ hτ hhalf
    refine ⟨Z, hZ, ?_⟩
    rintro ⟨W₀, u⟩ hx hu W M hWM hW hM
    obtain ⟨Wst, Mst, hlim, hpos, hW0, hM0, hgram, hspan⟩ :=
      hmain W₀ u hx hu W M ((hsol τ A W M).mpr hWM) hW hM
    exact ⟨(Wst, Mst), ⟨⟨hpos, hW0, hM0⟩, hgram, hspan.trans (hspace A c)⟩, hlim⟩
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    obtain ⟨Z, hZ, hmain⟩ := h n k hk hkn A hA c (by rw [← hspace]; exact hc) τ hτ hhalf
    refine ⟨Z, hZ, ?_⟩
    intro W₀ u hx hu W M hWM hW hM
    obtain ⟨⟨Wst, Mst⟩, ⟨⟨hpos, hW0, hM0⟩, hgram, hspan⟩, hlim⟩ :=
      hmain (W₀, u) hx hu W M ((hsol τ A W M).mp hWM) hW hM
    exact ⟨Wst, Mst, hlim, hpos, hW0, hM0, hgram, hspan.trans (hspace A c).symm⟩

end HebbianPCA.Catalogue
