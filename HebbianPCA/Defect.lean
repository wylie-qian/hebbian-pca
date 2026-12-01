import HebbianPCA.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The exact evolution of the unnormalized filter defect. -/

open Set
open scoped BigOperators Matrix

namespace HebbianPCA

variable {k n : ℕ}

def defect (τ : ℝ) (W : Weight k n) (M : Weight k k) : Weight k k :=
  W * Wᵀ - (2 * τ) • (M * M)

/-- The defect's Leibniz rule with the ODE right-hand sides substituted. -/
theorem defect_leibniz {τ : ℝ} (hτ : τ ≠ 0) {A : Weight n n} (hA : A.IsSymm)
    (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • defect τ W M + (4 * (1 - 2 * τ)) • (M * M) := by
  let B := W * A * Wᵀ
  have hM_symm : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hInv_symm : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_symm]
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hWW : rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ =
      (2 : ℝ) • (M⁻¹ * B - W * Wᵀ) + (2 : ℝ) • (B * M⁻¹ - W * Wᵀ) := by
    simp only [rhsW, filters, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA.eq, hInv_symm,
      B, Matrix.mul_assoc]
  have hRhs : rhsM τ A W M = τ⁻¹ • (M⁻¹ * B * M⁻¹ - M) := by
    simp only [rhsM, B, Matrix.mul_assoc]
  have hLeft : (M⁻¹ * B * M⁻¹) * M = M⁻¹ * B :=
    Matrix.nonsing_inv_mul_cancel_right M _ hdet
  have hRight : M * (M⁻¹ * B * M⁻¹) = B * M⁻¹ := by
    rw [Matrix.mul_assoc M⁻¹ B M⁻¹, Matrix.mul_nonsing_inv_cancel_left M _ hdet]
  have hScalar : (2 * τ) * τ⁻¹ = 2 := by field_simp
  have hMM : (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (2 : ℝ) • (M⁻¹ * B - M * M + (B * M⁻¹ - M * M)) := by
    simp only [hRhs, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hLeft,
      hRight, ← smul_add, smul_smul, hScalar]
  rw [hWW, hMM, defect]
  module

theorem hasDerivWithinAt_matrix_mul_apply {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)

/-- Along a solution, `D = WWᵀ − 2τM²` satisfies `D' = −4D + 4(1−2τ)M²` entrywise. -/
theorem IsSolution.hasDerivWithinAt_defect {τ : ℝ} (hτ : τ ≠ 0)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun s => defect τ (W s) (M s) i j)
      (((-4 : ℝ) • defect τ (W t) (M t) + (4 * (1 - 2 * τ)) • (M t * M t)) i j)
      (Ici 0) t := by
  obtain ⟨hM, hW', hM'⟩ := h t ht
  have hW'T : ∀ a b, HasDerivWithinAt (fun u => (W u)ᵀ a b)
      ((rhsW A (W t) (M t))ᵀ a b) (Ici 0) t := fun a b => hW' b a
  have hWW := hasDerivWithinAt_matrix_mul_apply hW' hW'T i j
  have hMM := hasDerivWithinAt_matrix_mul_apply hM' hM' i j
  rw [← defect_leibniz hτ hA (W t) hM]
  exact hWW.sub (hMM.const_smul (2 * τ))

/-- For strict timescales this is the matrix whose positive square root enters the potential. -/
noncomputable def normalizedDefect (τ : ℝ) (W : Weight k n) (M : Weight k k) : Weight k k :=
  (1 - 2 * τ)⁻¹ • defect τ W M

theorem smul_normalizedDefect {τ : ℝ} (hε : 1 - 2 * τ ≠ 0) (W : Weight k n) (M : Weight k k) :
    (1 - 2 * τ) • normalizedDefect τ W M = defect τ W M := by
  rw [normalizedDefect, smul_smul, mul_inv_cancel₀ hε, one_smul]

/-- `X = D / (1 − 2τ)` satisfies `X' = 4(M² − X)`. -/
theorem IsSolution.hasDerivWithinAt_normalizedDefect {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun s => normalizedDefect τ (W s) (M s) i j)
      (((4 : ℝ) • (M t * M t - normalizedDefect τ (W t) (M t))) i j) (Ici 0) t := by
  let ε : ℝ := 1 - 2 * τ
  have hScalar : ε⁻¹ * (4 * ε) = 4 := by field_simp [show ε ≠ 0 from hε]
  have hRate : ε⁻¹ • ((-4 : ℝ) • defect τ (W t) (M t) + (4 * ε) • (M t * M t)) =
      (4 : ℝ) • (M t * M t - normalizedDefect τ (W t) (M t)) := by
    change _ = (4 : ℝ) • (M t * M t - ε⁻¹ • defect τ (W t) (M t))
    rw [smul_add, smul_smul, smul_smul, hScalar, smul_sub, smul_smul]
    module
  rw [← hRate]
  exact (h.hasDerivWithinAt_defect hτ hA ht i j).const_smul ε⁻¹

end HebbianPCA
