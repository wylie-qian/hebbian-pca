import HebbianPCA.BadBasins
import HebbianPCA.EndpointConvergence

open Filter Set
open scoped Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- Combine a deterministic limit classification with the two null-basin
theorems in the original coordinates. -/
theorem principal_limit_of_classification {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hkn : k < n) {A C : Weight n n} (hA : A.PosDef) (hC : C*C = A) (hCs : C.IsSymm)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    (hclass : ∀ W M, IsSolution τ A W M →
      (∃ s, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t,M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p)) :
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c) := by
  obtain ⟨Z,hZ,hexcl⟩ := almostEvery_excludes_bad_point_limits hτ hhalf hkn hA hC hCs hc
  refine ⟨Z,hZ,?_⟩
  intro x hx hM W M hs hw₀ hm₀
  obtain ⟨hbound,hinter⟩ := hexcl x hx hM W M hs hw₀ hm₀
  rcases hclass W M hs with ⟨p,he,hl⟩ | ⟨p,hp,hl⟩
  · exact ⟨p,hinter p he hl,hl⟩
  · exact (hbound p hp hl).elim

/-- End-to-end reproduction of the endpoint for the original phase space. -/
theorem endpoint_principal_limit (hkn : k < n) {A : Weight n n} (hA : A.PosDef)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k) :
    ForAlmostEverySolution (k := k) (1/2) A (ConvergesToPrincipalEquilibrium (1/2) A c) := by
  obtain ⟨hs,hC⟩ := covariance_sqrt_factor hA.posSemidef
  apply principal_limit_of_classification (by norm_num) le_rfl hkn hA hC hs hc
  intro W M h
  rcases h.endpoint_limit_equilibrium_or_boundary hA hC hs with hgood | ⟨p,hl,hμ,hK,hne,hKG,_⟩
  · exact Or.inl hgood
  · exact Or.inr ⟨p,⟨hμ,hK,hne,hKG⟩,hl⟩

end HebbianPCA
