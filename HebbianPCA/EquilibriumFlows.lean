import HebbianPCA.BoundaryField
import HebbianPCA.InteriorInstability
import HebbianPCA.LocalFlow

open Set

namespace HebbianPCA

private theorem exists_expanding_local_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : E} {f : E → E} (hf : ContDiffAt ℝ 1 f p) (hzero : f p = 0)
    (he : ∃ v : E, ∃ c : ℝ, v ≠ 0 ∧ 0 < c ∧ fderiv ℝ f p v = c • v) :
    ∃ S : LocalFlowSegment f p, ∃ v : E, ∃ c : ℝ, v ≠ 0 ∧ 0 < c ∧ ∀ t ∈ Ioc 0 S.duration,
      fderiv ℝ (fun x => S.curve x t) p v = Real.exp (t*c) • v ∧ 1 < Real.exp (t*c) := by
  obtain ⟨S⟩ := exists_localFlowSegment hf
  obtain ⟨v,c,hv,hc,he⟩ := he
  refine ⟨S,v,c,hv,hc,fun t ht => ⟨?_,Real.one_lt_exp_iff.mpr (mul_pos ht.1 hc)⟩⟩
  rw [(S.timeMap_hasStrictFDerivAt hzero (hf.hasStrictFDerivAt le_rfl)
    (show t ∈ Icc 0 S.duration from ⟨ht.1.le,ht.2⟩)).hasFDerivAt.fderiv]
  exact exp_apply_eigenvector _ he t

/-- Every singular boundary equilibrium admits a local flow of positive duration
whose positive time maps have a common expanding tangent direction. -/
theorem exists_expanding_boundary_flow {k n : ℕ} (hkn : k < n) {q : ℝ} (hq : 0 < q)
    {A : Weight n n} (hA : A.PosDef) (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hK : (symOf p.1.2).PosSemidef) (hne : symOf p.1.2 ≠ 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    ∃ S : LocalFlowSegment (extendedField q A) p, ∃ v : ExtendedCoordinates k n, ∃ c : ℝ,
      v ≠ 0 ∧ 0 < c ∧ ∀ t ∈ Ioc 0 S.duration,
      fderiv ℝ (fun x => S.curve x t) p v = Real.exp (t*c) • v ∧ 1 < Real.exp (t*c) :=
  exists_expanding_local_flow (contDiff_extendedField q A).contDiffAt
    (extendedField_eq_zero_on_boundary q A p hμ hKG)
    (boundaryField_positive_eigenvalue hkn hq hA p hμ hK hne hKG)

/-- The analogous common expanding direction of positive time maps exists for
each nonprincipal interior equilibrium of the original system. -/
theorem exists_expanding_nonprincipal_flow {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) {s : ℝ} (hs : Module.finrank ℝ (topSpace A s) = k)
    {p : InitialCoordinates k n} (heq : IsEquilibrium τ A (Matrix.of p.1,symOf p.2))
    (hwrong : (Matrix.of p.1,symOf p.2) ∉ principalEquilibria τ A s) :
    ∃ S : LocalFlowSegment (coordinateField τ A) p, ∃ v : InitialCoordinates k n, ∃ c : ℝ,
      v ≠ 0 ∧ 0 < c ∧ ∀ t ∈ Ioc 0 S.duration,
      fderiv ℝ (fun x => S.curve x t) p v = Real.exp (t*c) • v ∧ 1 < Real.exp (t*c) := by
  apply exists_expanding_local_flow (contDiffAt_coordinateField τ A p heq.1.det_pos.ne')
  · simp only [coordinateField,heq.2.1,heq.2.2]
    rfl
  · exact exists_positive_eigendirection_of_nonprincipal_equilibrium hτ hA hs heq hwrong

end HebbianPCA
