import HebbianPCA.PrincipalLimit
import HebbianPCA.StrictConvergence
import HebbianPCA.StrictLimit
import HebbianPCA.Eigengap
import HebbianPCA.Convergence

namespace HebbianPCA

/-- Almost every initialization selects a single principal equilibrium at
each fixed timescale in the open interval. -/
theorem strict_principal_limit : StrictTimescaleConvergence := by
  intro n k hk hkn A hA c hc τ hτ hhalf
  obtain ⟨hs,hC⟩ := covariance_sqrt_factor hA.posSemidef
  apply principal_limit_of_classification hτ hhalf.le hkn hA hC hs hc
  intro W M h
  apply h.limit_equilibrium_or_boundary_of_strict_projected_convergence hτ hhalf hA hC hs
  intro r d κ hr hκ Klimit hK hdom U V hU hV hKV hproj
  exact h.strict_projected_converges hτ hhalf hκ hA hK hdom U V hU hV hKV hproj

/-- The catalogue includes the endpoint. -/
theorem leaderboardPointConvergence : LeaderboardPointTarget := by
  intro n k hk hkn A hA c hc τ hτ hhalf
  rcases lt_or_eq_of_le hhalf with hlt | rfl
  · exact strict_principal_limit n k hk hkn A hA c hc τ hτ hlt
  · exact endpoint_principal_limit hkn hA hc

theorem paperSetConvergence : PaperSetConvergenceTarget :=
  paperSetConvergenceTarget_iff.mpr strict_principal_limit.setConvergence

/-- The original eigengap formulation, with eigenvalues ordered decreasingly
and indexed from zero. Distance uses the product Frobenius metric. -/
theorem paper_eigengap_convergence {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {A : Weight n n} (hA : A.PosDef)
    (hgap : descendingEigenvalues hA.isHermitian ⟨k,hkn⟩ <
      descendingEigenvalues hA.isHermitian ⟨k-1,by omega⟩)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1/2) :
    GlobalExistenceAndUniqueness k τ A ∧
      ForAlmostEverySolution (k := k) τ A
        (ApproachesPrincipalEquilibria τ A (descendingEigenvalues hA.isHermitian ⟨k,hkn⟩)) :=
  paperSetConvergence n k hk hkn A hA _ (finrank_topSpace_at_eigengap _ hk hkn hgap) τ hτ hhalf

end HebbianPCA
