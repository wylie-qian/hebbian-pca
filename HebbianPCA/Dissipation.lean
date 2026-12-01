import HebbianPCA.Defect
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! Matrix inequalities from the dissipation calculation. -/

open Set
open scoped BigOperators Matrix

namespace HebbianPCA

variable {k n : ℕ}

/-- The pairing of the inverse difference and the square difference is a sum of negative
weighted squares. The order of the factors does not require the matrices to commute. -/
theorem trace_inv_sub_mul_sq_sub {M N : Weight k k} (hM : M.PosDef) (hN : N.PosDef) :
    Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) =
      -Matrix.trace ((M - N)ᵀ * M⁻¹ * (M - N)) -
        Matrix.trace ((M - N)ᵀ * N⁻¹ * (M - N)) := by
  let Δ := M - N
  change _ = -Matrix.trace (Δᵀ * M⁻¹ * Δ) - Matrix.trace (Δᵀ * N⁻¹ * Δ)
  have hΔ : Δᵀ = Δ := by
    have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    simp only [Δ, Matrix.transpose_sub, hMs, hNs]
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hNd : IsUnit N.det := hN.det_pos.ne'.isUnit
  have hInv : M⁻¹ - N⁻¹ = -(M⁻¹ * Δ * N⁻¹) := by
    simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul M hMd, one_mul,
      Matrix.mul_nonsing_inv_cancel_right N _ hNd, neg_sub]
  have hSq : M * M - N * N = N * Δ + Δ * M := by
    dsimp [Δ]
    noncomm_ring
  have hLeft : M⁻¹ * Δ * N⁻¹ * (N * Δ) = M⁻¹ * Δ * Δ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right N _ hNd]
  have hTraceRight : Matrix.trace (M⁻¹ * Δ * N⁻¹ * (Δ * M)) =
      Matrix.trace (Δ * N⁻¹ * Δ) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ M,
      ← Matrix.mul_assoc M (M⁻¹ * Δ * N⁻¹) Δ,
      ← Matrix.mul_assoc M (M⁻¹ * Δ) N⁻¹,
      Matrix.mul_nonsing_inv_cancel_left M _ hMd]
  rw [hInv, hSq, Matrix.neg_mul, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add,
    hLeft, Matrix.trace_mul_cycle, hTraceRight, hΔ, neg_add_rev, sub_eq_add_neg, add_comm]

private theorem diag_transpose_mul_mul {M : Weight k k} {X : Weight k n} (j : Fin n) :
    (Xᵀ * M * X) j j = dotProduct (fun i => X i j) (M *ᵥ fun i => X i j) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem trace_weighted_square_nonneg {M : Weight k k} (hM : M.PosDef) (X : Weight k n) :
    0 ≤ Matrix.trace (Xᵀ * M * X) := by
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.diag_apply, diag_transpose_mul_mul]
  simpa using hM.posSemidef.2 (fun i => X i j)

private theorem trace_weighted_square_pos {M : Weight k k} {X : Weight k n}
    (hM : M.PosDef) (hX : X ≠ 0) :
    0 < Matrix.trace (Xᵀ * M * X) := by
  have hColumn : ∃ j : Fin n, (fun i => X i j) ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    exact congrFun (h j) i
  obtain ⟨j, hj⟩ := hColumn
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rw [Matrix.diag_apply, diag_transpose_mul_mul]
    simpa using hM.posSemidef.2 (fun a => X a i)
  · rw [Matrix.diag_apply, diag_transpose_mul_mul]
    simpa using hM.2 (fun i => X i j) hj

theorem trace_inv_sub_mul_sq_sub_nonpos {M N : Weight k k} (hM : M.PosDef) (hN : N.PosDef) :
    Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) ≤ 0 := by
  rw [trace_inv_sub_mul_sq_sub hM hN]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (trace_weighted_square_nonneg hM.inv _)).trans
    (trace_weighted_square_nonneg hN.inv _))

/-- Strict dissipation holds at different positive definite matrices. -/
theorem trace_inv_sub_mul_sq_sub_neg {M N : Weight k k} (hM : M.PosDef) (hN : N.PosDef)
    (hne : M ≠ N) : Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) < 0 := by
  rw [trace_inv_sub_mul_sq_sub hM hN]
  have hΔ : M - N ≠ 0 := sub_ne_zero.mpr hne
  exact sub_neg.mpr ((neg_neg_of_pos (trace_weighted_square_pos hM.inv hΔ)).trans_le
    (trace_weighted_square_nonneg hN.inv _))

private theorem trace_inv_mul_square_rate {M : Weight k k} (hM : M.PosDef) (H : Weight k k) :
    Matrix.trace (M⁻¹ * (H * M + M * H)) = 2 * Matrix.trace H := by
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_cycle',
    Matrix.mul_nonsing_inv_cancel_left M H hdet, Matrix.nonsing_inv_mul_cancel_left M H hdet,
    two_mul]

private theorem trace_inv_mul_gram_rate {M : Weight k k} (hM : M.PosDef) (W H : Weight k n) :
    Matrix.trace (M⁻¹ * (H * Wᵀ + W * Hᵀ)) = 2 * Matrix.trace (H * Wᵀ * M⁻¹) := by
  have hInv : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hSecond : Matrix.trace (M⁻¹ * (W * Hᵀ)) = Matrix.trace (H * Wᵀ * M⁻¹) := by
    rw [← Matrix.trace_transpose (M⁻¹ * (W * Hᵀ))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hInv]
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm M⁻¹ (H * Wᵀ), hSecond, two_mul]

private theorem trace_kinetic_pair {A : Weight n n} (hA : A.PosDef)
    {M : Weight k k} (hM : M.PosDef) (W : Weight k n) :
    Matrix.trace (rhsW A W M * A⁻¹ * Wᵀ) +
        (1 / 2 : ℝ) * Matrix.trace (rhsW A W M * A⁻¹ * (rhsW A W M)ᵀ) =
      Matrix.trace (rhsW A W M * Wᵀ * M⁻¹) := by
  let H := rhsW A W M
  change Matrix.trace (H * A⁻¹ * Wᵀ) + (1 / 2 : ℝ) * Matrix.trace (H * A⁻¹ * Hᵀ) = _
  have hW : W + (1 / 2 : ℝ) • H = M⁻¹ * W * A := by
    dsimp only [H, rhsW, filters]
    module
  have hA_symm : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hM_inv_symm : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hdet : IsUnit A.det := hA.det_pos.ne'.isUnit
  calc
    _ = Matrix.trace (H * A⁻¹ * (W + (1 / 2 : ℝ) • H)ᵀ) := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    _ = _ := by
      rw [hW, Matrix.transpose_mul, Matrix.transpose_mul, hA_symm, hM_inv_symm,
        Matrix.mul_assoc H A⁻¹, Matrix.nonsing_inv_mul_cancel_left A _ hdet, ← Matrix.mul_assoc]

/-- The algebraic dissipation identity when `N² = X` and `N'` solves the differentiated
square-root relation. Each product retains its matrix order. -/
theorem dissipation_rate {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    {A : Weight n n} (hA : A.PosDef) (W : Weight k n) {M N : Weight k k}
    (hM : M.PosDef) (hN : N.PosDef) (hSquare : N * N = normalizedDefect τ W M)
    (Nrate : Weight k k) (hNrate : Nrate * N + N * Nrate = (4 : ℝ) • (M * M - N * N)) :
    Matrix.trace (rhsW A W M * A⁻¹ * Wᵀ) - (2 * τ) * Matrix.trace (rhsM τ A W M) -
        (1 - 2 * τ) * Matrix.trace Nrate =
      -(1 / 2 : ℝ) * Matrix.trace (rhsW A W M * A⁻¹ * (rhsW A W M)ᵀ) +
        (2 * (1 - 2 * τ)) * Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) := by
  let ε := 1 - 2 * τ
  let Wrate := rhsW A W M
  let Mrate := rhsM τ A W M
  have hA_symm : A.IsSymm := by simpa [Matrix.IsSymm] using hA.isHermitian.eq
  have hScaled : ε • (N * N) = defect τ W M := by
    rw [hSquare]
    exact smul_normalizedDefect hε W M
  have hGram : Wrate * Wᵀ + W * Wrateᵀ =
      (2 * τ) • (Mrate * M + M * Mrate) + (4 * ε) • (M * M - N * N) := by
    calc
      _ = (-4 : ℝ) • defect τ W M + (4 * ε) • (M * M) +
          (2 * τ) • (Mrate * M + M * Mrate) :=
        sub_eq_iff_eq_add.mp (defect_leibniz hτ hA_symm W hM)
      _ = _ := by rw [← hScaled, smul_sub, smul_smul]; module
  have hMtrace : Matrix.trace (M⁻¹ * (Wrate * Wᵀ + W * Wrateᵀ)) =
      2 * (2 * τ) * Matrix.trace Mrate + (4 * ε) * Matrix.trace (M⁻¹ * (M * M - N * N)) := by
    rw [hGram, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, trace_inv_mul_square_rate hM, smul_eq_mul, smul_eq_mul]
    ring
  have hGramTrace := (trace_inv_mul_gram_rate hM W Wrate).symm.trans hMtrace
  have hNtrace : 2 * Matrix.trace Nrate = 4 * Matrix.trace (N⁻¹ * (M * M - N * N)) := by
    rw [← trace_inv_mul_square_rate hN, hNrate, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hKinetic := trace_kinetic_pair hA hM W
  rw [Matrix.sub_mul, Matrix.trace_sub]
  linear_combination hKinetic + (1 / 2 : ℝ) * hGramTrace - (ε / 2) * hNtrace

theorem dissipation_rate_nonpos {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) (W : Weight k n) {M N : Weight k k}
    (hM : M.PosDef) (hN : N.PosDef) (hSquare : N * N = normalizedDefect τ W M)
    (Nrate : Weight k k) (hNrate : Nrate * N + N * Nrate = (4 : ℝ) • (M * M - N * N)) :
    Matrix.trace (rhsW A W M * A⁻¹ * Wᵀ) - (2 * τ) * Matrix.trace (rhsM τ A W M) -
        (1 - 2 * τ) * Matrix.trace Nrate ≤ 0 := by
  have hε : 0 < 1 - 2 * τ := by linarith
  rw [dissipation_rate hτ.ne' hε.ne' hA W hM hN hSquare Nrate hNrate]
  have hKinetic := trace_weighted_square_nonneg hA.inv (rhsW A W M)ᵀ
  rw [Matrix.transpose_transpose] at hKinetic
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hKinetic)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (trace_inv_sub_mul_sq_sub_nonpos hM hN))

/-- The only zeros of the dissipation rate have both `W' = 0` and `M = N`. -/
theorem dissipation_rate_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) (W : Weight k n) {M N : Weight k k}
    (hM : M.PosDef) (hN : N.PosDef) (hSquare : N * N = normalizedDefect τ W M)
    (Nrate : Weight k k) (hNrate : Nrate * N + N * Nrate = (4 : ℝ) • (M * M - N * N)) :
    Matrix.trace (rhsW A W M * A⁻¹ * Wᵀ) - (2 * τ) * Matrix.trace (rhsM τ A W M) -
        (1 - 2 * τ) * Matrix.trace Nrate = 0 ↔ rhsW A W M = 0 ∧ M = N := by
  have hε : 0 < 1 - 2 * τ := by linarith
  rw [dissipation_rate hτ.ne' hε.ne' hA W hM hN hSquare Nrate hNrate]
  constructor
  · intro hZero
    let H := rhsW A W M
    have hKinetic := trace_weighted_square_nonneg hA.inv Hᵀ
    rw [Matrix.transpose_transpose] at hKinetic
    have hKinetic_nonpos : -(1 / 2 : ℝ) * Matrix.trace (H * A⁻¹ * Hᵀ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) hKinetic
    have hComparison_nonpos : (2 * (1 - 2 * τ)) * Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (trace_inv_sub_mul_sq_sub_nonpos hM hN)
    change -(1 / 2 : ℝ) * Matrix.trace (H * A⁻¹ * Hᵀ) +
      (2 * (1 - 2 * τ)) * Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) = 0 at hZero
    constructor
    · by_contra hW
      have hTranspose : Hᵀ ≠ 0 := by
        intro hz
        exact hW (by simpa using congrArg Matrix.transpose hz)
      have hKinetic_pos := trace_weighted_square_pos hA.inv hTranspose
      rw [Matrix.transpose_transpose] at hKinetic_pos
      have hKinetic_neg : -(1 / 2 : ℝ) * Matrix.trace (H * A⁻¹ * Hᵀ) < 0 :=
        mul_neg_of_neg_of_pos (by norm_num) hKinetic_pos
      exact (add_neg_of_neg_of_nonpos hKinetic_neg hComparison_nonpos).ne hZero
    · by_contra hne
      have hComparison_neg : (2 * (1 - 2 * τ)) * Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (trace_inv_sub_mul_sq_sub_neg hM hN hne)
      exact (add_neg_of_nonpos_of_neg hKinetic_nonpos hComparison_neg).ne hZero
  · rintro ⟨hW, rfl⟩
    simp [hW]

/-- A stationary feedforward weight and zero square-root discrepancy also force the
lateral weight to be stationary. -/
theorem isEquilibrium_of_rhsW_zero_of_normalizedDefect_eq {τ : ℝ} (hε : 1 - 2 * τ ≠ 0)
    {A : Weight n n} {W : Weight k n} {M : Weight k k} (hM : M.PosDef)
    (hW : rhsW A W M = 0) (hSquare : normalizedDefect τ W M = M * M) :
    IsEquilibrium τ A (W, M) := by
  refine ⟨hM, hW, ?_⟩
  have hWraw : M⁻¹ * W * A = W := by
    apply sub_eq_zero.mp
    have hHalf := congrArg (fun X : Weight k n => (1 / 2 : ℝ) • X) hW
    norm_num [rhsW, filters, smul_smul] at hHalf
    exact hHalf
  have hScale := smul_normalizedDefect hε W M
  rw [hSquare] at hScale
  have hGram : W * Wᵀ = M * M := by
    calc
      W * Wᵀ = defect τ W M + (2 * τ) • (M * M) := by rw [defect, sub_add_cancel]
      _ = _ := by rw [← hScale]; module
  change rhsM τ A W M = 0
  rw [rhsM, hWraw, hGram, Matrix.mul_nonsing_inv_cancel_right M M hM.det_pos.ne'.isUnit,
    sub_self, smul_zero]

noncomputable def potential (τ : ℝ) (A : Weight n n) (W : Weight k n) (M N : Weight k k) : ℝ :=
  (1 / 2) * Matrix.trace (W * A⁻¹ * Wᵀ) - (2 * τ) * Matrix.trace M - (1 - 2 * τ) * Matrix.trace N

private theorem hasDerivWithinAt_matrix_trace {X : ℝ → Weight k k} {Xrate : Weight k k}
    {s : Set ℝ} {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun u => X u i j) (Xrate i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (X u)) (Matrix.trace Xrate) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => h i i

/-- The potential's derivative along an ODE solution with a differentiable positive square
root of the normalized defect. -/
theorem IsSolution.hasDerivWithinAt_potential {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M N : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (hN : (N t).PosDef)
    (hSquare : ∀ s ∈ Ici (0 : ℝ), N s * N s = normalizedDefect τ (W s) (M s))
    {Nrate : Weight k k}
    (hN' : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Nrate i j) (Ici 0) t) :
    HasDerivWithinAt (fun s => potential τ A (W s) (M s) (N s))
      (-(1 / 2 : ℝ) * Matrix.trace (rhsW A (W t) (M t) * A⁻¹ * (rhsW A (W t) (M t))ᵀ) +
        (2 * (1 - 2 * τ)) * Matrix.trace (((M t)⁻¹ - (N t)⁻¹) * (M t * M t - N t * N t)))
      (Ici 0) t := by
  obtain ⟨hM, hW', hM'⟩ := h t ht
  let Wrate := rhsW A (W t) (M t)
  have hASymm : A.IsSymm := by simpa [Matrix.IsSymm] using hA.isHermitian.eq
  have hAInvSymm : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hNrate : Nrate * N t + N t * Nrate = (4 : ℝ) • (M t * M t - N t * N t) := by
    rw [hSquare t ht]
    ext i j
    have hProduct := hasDerivWithinAt_matrix_mul_apply hN' hN' i j
    have hX := hProduct.congr_of_mem
      (fun u hu => congrArg (fun X : Weight k k => X i j) (hSquare u hu).symm) ht
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hX
      (h.hasDerivWithinAt_normalizedDefect hτ hε hASymm ht i j)
  have hConstA (i j : Fin n) : HasDerivWithinAt (fun _ => A⁻¹ i j) 0 (Ici 0) t :=
    hasDerivWithinAt_const _ _ _
  have hWA' (i : Fin k) (j : Fin n) :
      HasDerivWithinAt (fun u => (W u * A⁻¹) i j) ((Wrate * A⁻¹) i j) (Ici 0) t := by
    have hProduct := hasDerivWithinAt_matrix_mul_apply (Y' := (0 : Weight n n)) hW' hConstA i j
    simpa only [Matrix.mul_zero, add_zero] using hProduct
  have hWT' (i : Fin n) (j : Fin k) :
      HasDerivWithinAt (fun u => (W u)ᵀ i j) (Wrateᵀ i j) (Ici 0) t := hW' j i
  have hTrace := hasDerivWithinAt_matrix_trace (hasDerivWithinAt_matrix_mul_apply hWA' hWT')
  have hTraceSymm : Matrix.trace (W t * A⁻¹ * Wrateᵀ) = Matrix.trace (Wrate * A⁻¹ * (W t)ᵀ) := by
    rw [← Matrix.trace_transpose (W t * A⁻¹ * Wrateᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAInvSymm, Matrix.mul_assoc]
  have hKinetic := hTrace.const_mul (1 / 2 : ℝ)
  rw [Matrix.trace_add, hTraceSymm, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ (by norm_num), one_mul] at hKinetic
  have hPotential := (hKinetic.sub ((hasDerivWithinAt_matrix_trace hM').const_mul (2 * τ))).sub
    ((hasDerivWithinAt_matrix_trace hN').const_mul (1 - 2 * τ))
  rw [dissipation_rate hτ hε hA (W t) hM hN (hSquare t ht) Nrate hNrate] at hPotential
  exact hPotential

end HebbianPCA
