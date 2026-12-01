import HebbianPCA.Model
import Mathlib.Data.Real.StarOrdered

/-! Existence of principal equilibria under the spectral cutoff hypothesis. -/

open Set
open scoped Matrix BigOperators

namespace HebbianPCA

variable {k n : ℕ}

/-- An orthonormal frame of principal eigenvectors gives an equilibrium. -/
theorem mem_principalEquilibria_of_eigenfilters (τ : ℝ) {A : Weight n n} {c : ℝ}
    (F : Weight k n) (e : Fin k → ℝ) (he : ∀ i, 0 < e i)
    (hGram : F * Fᵀ = 1) (hEigen : F * A = Matrix.diagonal e * F)
    (hSpan : Submodule.span ℝ (range fun i => F i) = topSpace A c) :
    (Matrix.diagonal e * F, Matrix.diagonal e) ∈ principalEquilibria τ A c := by
  let M := Matrix.diagonal e
  let W := M * F
  change (W, M) ∈ principalEquilibria τ A c
  change F * A = W at hEigen
  have hM : M.PosDef := Matrix.PosDef.diagonal he
  have hInv : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hF : filters W M = F :=
    Matrix.nonsing_inv_mul_cancel_left M F hM.det_pos.ne'.isUnit
  have hCov : M⁻¹ * W * A * Wᵀ * M⁻¹ = F * A * Fᵀ := by
    calc
      _ = (M⁻¹ * W) * A * (M⁻¹ * W)ᵀ := by
        simp only [Matrix.transpose_mul, hInv, Matrix.mul_assoc]
      _ = _ := by rw [← filters, hF]
  refine ⟨⟨hM, ?_, ?_⟩, ?_, ?_⟩
  · rw [rhsW, hF, hEigen, sub_self, smul_zero]
  · rw [rhsM, hCov, hEigen]
    change τ⁻¹ • (M * F * Fᵀ - M) = 0
    rw [Matrix.mul_assoc, hGram, Matrix.mul_one, sub_self, smul_zero]
  · simpa only [hF] using hGram
  · simpa only [hF] using hSpan

/-- In any eigenbasis the span of the selected basis vectors is the whole
eigenspace sum above the threshold, including all multiplicities. -/
theorem span_above_eigenbasis (A : Weight n n) (c : ℝ)
    (b : Basis (Fin n) ℝ (Fin n → ℝ)) (e : Fin n → ℝ)
    (hEigen : ∀ i, A *ᵥ b i = e i • b i) :
    Submodule.span ℝ (range fun i : {i : Fin n // c < e i} => b i.1) = topSpace A c := by
  classical
  have hCoord (i : Fin n) : (b.coord i).comp (Matrix.toLin' A) = e i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, hEigen, map_smul, LinearMap.smul_apply]
    change e j * b.repr (b j) i = e i * b.repr (b j) i
    by_cases h : j = i
    · rw [h]
    · simp [Basis.repr_self, Finsupp.single_apply, h]
  let Above := {i : Fin n // c < e i}
  have hSpan : Submodule.span ℝ (range fun i : Above => b i.1) = topSpace A c := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (le_iSup (fun a : Ioi c => Module.End.eigenspace (Matrix.toLin' A) a.1)
        ⟨e i.1, i.2⟩) (Module.End.mem_eigenspace_iff.mpr (hEigen i.1))
    · apply iSup_le
      intro a v hv
      have hValue := Module.End.mem_eigenspace_iff.mp hv
      rw [← b.sum_repr v]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : c < e i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hcoeff := DFunLike.congr_fun (hCoord i) v
        rw [LinearMap.comp_apply, hValue, map_smul, LinearMap.smul_apply] at hcoeff
        change a.1 * b.repr v i = e i * b.repr v i at hcoeff
        have hz : b.repr v i = 0 := by
          by_contra hn
          exact hi ((mul_right_cancel₀ hn hcoeff) ▸ a.2)
        simp [hz]
  exact hSpan

/-- A cutoff of dimension `k` selects exactly enough orthonormal eigenvectors to give a
principal equilibrium. This works even when eigenvalues within the selected group repeat. -/
theorem principalEquilibria_nonempty (τ : ℝ) {A : Weight n n} (hA : A.PosDef) {c : ℝ}
    (hk : Module.finrank ℝ (topSpace A c) = k) :
    (principalEquilibria τ A c : Set (State k n)).Nonempty := by
  classical
  let e := hA.isHermitian.eigenvalues
  let b := hA.isHermitian.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  have hEigen (i : Fin n) : A *ᵥ b i = e i • b i :=
    hA.isHermitian.mulVec_eigenvectorBasis i
  let Above := {i : Fin n // c < e i}
  have hSpan := span_above_eigenbasis A c b e hEigen
  have hCard : Fintype.card Above = k := by
    have hLI : LinearIndependent ℝ (fun i : Above => b i.1) :=
      b.linearIndependent.comp _ Subtype.val_injective
    rw [← finrank_span_eq_card hLI, hSpan, hk]
  let selected : Fin k ≃ Above := Fintype.equivOfCardEq ((Fintype.card_fin k).trans hCard.symm)
  let F : Weight k n := Matrix.of fun i => b (selected i).1
  let values : Fin k → ℝ := fun i => e (selected i).1
  have hGram : F * Fᵀ = 1 := by
    ext i j
    change dotProduct (b (selected i).1) (b (selected j).1) = (1 : Weight k k) i j
    have hInner := orthonormal_iff_ite.mp hA.isHermitian.eigenvectorBasis.orthonormal
      (selected j).1 (selected i).1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hInner
    change dotProduct (b (selected i).1) (star (b (selected j).1)) = _ at hInner
    by_cases hij : i = j
    · simpa [hij, Matrix.one_apply] using hInner
    · have hne : (selected j).1 ≠ (selected i).1 :=
        fun eq => hij ((selected.injective (Subtype.ext eq)).symm)
      simpa [hij, hne, Matrix.one_apply] using hInner
  have hF : F * A = Matrix.diagonal values * F := by
    have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply_eq_vecMul, ← Matrix.mulVec_transpose, hAs]
    exact congrFun (hEigen (selected i).1) j
  have hRange : (range fun i => F i) = range (fun i : Above => b i.1) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨selected i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨selected.symm i, ?_⟩
      change b (selected (selected.symm i)).1 = b i.1
      rw [selected.apply_symm_apply]
  exact ⟨_, mem_principalEquilibria_of_eigenfilters τ F values
    (fun i => hA.eigenvalues_pos (selected i).1) hGram hF (hRange ▸ hSpan)⟩

end HebbianPCA
