import HebbianPCA.Equilibria
import Mathlib.Data.Fin.Tuple.Sort

open Set
open scoped Matrix

namespace HebbianPCA

variable {n k : ℕ} {A : Weight n n}

/-- Eigenvalues listed with multiplicity, in decreasing order. -/
noncomputable def descendingEigenvalues (hA : A.IsHermitian) : Fin n → ℝ :=
  hA.eigenvalues ∘ Tuple.sort (fun i => -hA.eigenvalues i)

theorem antitone_descendingEigenvalues (hA : A.IsHermitian) : Antitone (descendingEigenvalues hA) := by
  intro i j hij
  simpa [descendingEigenvalues,Function.comp_def] using
    (Tuple.monotone_sort (fun i => -hA.eigenvalues i) hij)

/-- The strict k-th eigengap of the paper gives exactly k independent
directions above the next eigenvalue, with zero-based Lean indices. -/
theorem finrank_topSpace_at_eigengap (hA : A.IsHermitian) (hk : 1 ≤ k) (hkn : k < n)
    (hgap : descendingEigenvalues hA ⟨k,hkn⟩ < descendingEigenvalues hA ⟨k-1,by omega⟩) :
    Module.finrank ℝ (topSpace A (descendingEigenvalues hA ⟨k,hkn⟩)) = k := by
  classical
  let e := descendingEigenvalues hA
  let σ := Tuple.sort (fun i => -hA.eigenvalues i)
  let b := (hA.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).reindex σ.symm
  have hb (i : Fin n) : A *ᵥ b i = e i • b i := by
    simpa [b,e,descendingEigenvalues,σ] using hA.mulVec_eigenvectorBasis (σ i)
  let c := e ⟨k,hkn⟩
  have hiff (i : Fin n) : c < e i ↔ i.val < k := by
    constructor
    · intro hi
      by_contra! hn
      exact (not_le_of_gt hi) (antitone_descendingEigenvalues hA (show (⟨k,hkn⟩ : Fin n) ≤ i from hn))
    · intro hi
      exact hgap.trans_le (antitone_descendingEigenvalues hA
        (show i ≤ (⟨k-1,by omega⟩ : Fin n) from Nat.le_pred_of_lt hi))
  let I := {i : Fin n // c < e i}
  let eq : I ≃ Fin k := {
    toFun := fun i => ⟨i.1.val,(hiff i.1).mp i.2⟩
    invFun := fun i => ⟨⟨i.val,i.isLt.trans hkn⟩,(hiff _).mpr i.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change Module.finrank ℝ (topSpace A c) = k
  rw [← span_above_eigenbasis A c b e hb]
  exact (finrank_span_eq_card (b.linearIndependent.comp (fun i : I => i.1) Subtype.val_injective)).trans
    ((Fintype.card_congr eq).trans (Fintype.card_fin _))

end HebbianPCA
