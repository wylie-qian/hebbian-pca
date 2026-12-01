import HebbianPCA.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Real.StarOrdered

/-! Positive eigenvectors of the matrix block in the boundary linearization. -/

open scoped Matrix

namespace HebbianPCA

variable {k n : ℕ}

private theorem exists_positive_eigenvector_of_quadratic {H : Weight n n}
    (hH : H.IsHermitian) {x : Fin n → ℝ} (hx : 0 < star x ⬝ᵥ (H *ᵥ x)) :
    ∃ (v : Fin n → ℝ) (b : ℝ), 0 < b ∧ v ≠ 0 ∧ H *ᵥ v = b • v := by
  classical
  have hspectral : H = (hH.eigenvectorUnitary : Weight n n) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Weight n n)ᴴ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hpositive : ∃ i, 0 < hH.eigenvalues i := by
    by_contra hn
    have hdiag : (Matrix.diagonal (fun i => -hH.eigenvalues i)).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => neg_nonneg.mpr (le_of_not_gt (fun hi => hn ⟨i, hi⟩)))
    have hp := hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Weight n n)
    rw [← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul, ← hspectral] at hp
    have hnonpos := hp.2 x
    rw [Matrix.neg_mulVec, dotProduct_neg] at hnonpos
    exact (not_lt_of_ge (neg_nonneg.mp hnonpos)) hx
  obtain ⟨i, hi⟩ := hpositive
  exact ⟨_, hH.eigenvalues i, hi, hH.eigenvectorBasis.orthonormal.ne_zero i,
    hH.mulVec_eigenvectorBasis i⟩

/-- A positive multiple of `A` minus the Gram matrix of a wide matrix has a positive eigenvalue. -/
theorem exists_positive_eigenvector_of_gram_sub (hkn : k < n) {A : Weight n n}
    (hA : A.PosDef) {q : ℝ} (hq : 0 < q) (G : Weight k n) :
    ∃ (v : Fin n → ℝ) (b : ℝ), 0 < b ∧ v ≠ 0 ∧
      (q • A - Gᵀ * G) *ᵥ v = b • v := by
  have hker : LinearMap.ker (Matrix.toLin' G) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_fin_fun] using hkn)
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hGx : G *ᵥ x = 0 := LinearMap.mem_ker.mp hxker
  have hscaled : (q • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have hgram := Matrix.isHermitian_transpose_mul_self G
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
  refine exists_positive_eigenvector_of_quadratic (hscaled.sub hgram) (x := x) ?_
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hGx, Matrix.mulVec_zero, sub_zero,
    Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  exact mul_pos hq (hA.2 x hxne)

/-- The boundary block `Δ ↦ K * Δ * (q • A - Gᵀ * G)` has a positive eigenvalue when
`K` is positive semidefinite and nonzero. The corresponding eigenmatrix is an outer product. -/
theorem exists_positive_eigenmatrix_of_boundary_block (hkn : k < n) {A : Weight n n}
    (hA : A.PosDef) {q : ℝ} (hq : 0 < q) (G : Weight k n) {K : Weight k k}
    (hK : K.PosSemidef) (hKne : K ≠ 0) :
    ∃ (Δ : Weight k n) (c : ℝ), 0 < c ∧ Δ ≠ 0 ∧
      K * Δ * (q • A - Gᵀ * G) = c • Δ := by
  classical
  obtain ⟨u, a, hane, hune, hKu⟩ := hK.isHermitian.exists_eigenvector_of_ne_zero hKne
  have hapos : 0 < a := by
    have hquad := hK.2 u
    rw [hKu, dotProduct_smul, smul_eq_mul] at hquad
    have hnorm : 0 < star u ⬝ᵥ u := by
      simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight k k).PosDef).2 u hune
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hquad hnorm) (Ne.symm hane)
  obtain ⟨v, b, hbpos, hvne, hHv⟩ := exists_positive_eigenvector_of_gram_sub hkn hA hq G
  let H := q • A - Gᵀ * G
  change H *ᵥ v = b • v at hHv
  have hH : Hᵀ = H := by
    have hAtranspose : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    simp [H, hAtranspose, Matrix.transpose_mul, Matrix.transpose_smul]
  have hright : v ᵥ* H = b • v := by
    rw [← hH, Matrix.vecMul_transpose, hHv]
  have hmulLeft : K * Matrix.vecMulVec u v = Matrix.vecMulVec (K *ᵥ u) v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  have hmulRight (w : Fin k → ℝ) :
      Matrix.vecMulVec w v * H = Matrix.vecMulVec w (v ᵥ* H) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
      mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hune
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
  refine ⟨Matrix.vecMulVec u v, a * b, mul_pos hapos hbpos, ?_, ?_⟩
  · intro hzero
    exact mul_ne_zero hi hj (congrArg (fun M : Weight k n => M i j) hzero)
  · change K * Matrix.vecMulVec u v * H = (a * b) • Matrix.vecMulVec u v
    rw [hmulLeft, hmulRight, hKu, hright]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem hasDerivAt_mul_apply {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c} {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) t) (i : Fin a) (j : Fin c) :
    HasDerivAt (fun s => (X s * Y s) i j) ((X' * Y t + X t * Y') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)

/-- At `K * G = 0` on the face `μ = 0`, the direction `(0, Δ, 0)` has zero derivative
in the `K` component and derivative `K * Δ * (q • A - Gᵀ * G)` in the `G` component. -/
theorem boundary_linearization_on_G (q : ℝ) (A : Weight n n) {K : Weight k k}
    (hK : K.IsSymm) {G : Weight k n} (hKG : K * G = 0) (Δ : Weight k n) :
    (∀ i j, HasDerivAt (fun s : ℝ => (-(K * (G + s • Δ) * (G + s • Δ)ᵀ * K)) i j) 0 0) ∧
    (∀ i j, HasDerivAt
      (fun s : ℝ => (K * (G + s • Δ) * (q • A - (G + s • Δ)ᵀ * (G + s • Δ))) i j)
      ((K * Δ * (q • A - Gᵀ * G)) i j) 0) := by
  let F := fun s : ℝ => G + s • Δ
  have hF0 : F 0 = G := by simp [F]
  have hF (i : Fin k) (j : Fin n) : HasDerivAt (fun s => F s i j) (Δ i j) 0 := by
    simpa only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (hasDerivAt_mul_const (x := (0 : ℝ)) (Δ i j)).const_add (G i j)
  have hFT (i : Fin n) (j : Fin k) : HasDerivAt (fun s => (F s)ᵀ i j) (Δᵀ i j) 0 :=
    hF j i
  have hKconst (i j : Fin k) : HasDerivAt (fun _ : ℝ => K i j) ((0 : Weight k k) i j) 0 :=
    hasDerivAt_const _ _
  have hKF (i : Fin k) (j : Fin n) : HasDerivAt (fun s => (K * F s) i j) ((K * Δ) i j) 0 :=
    by simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_mul_apply hKconst hF i j
  have hFTK (i : Fin n) (j : Fin k) :
      HasDerivAt (fun s => ((F s)ᵀ * K) i j) ((Δᵀ * K) i j) 0 :=
    by simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_mul_apply hFT hKconst i j
  have hGTK : Gᵀ * K = 0 := by
    simpa only [Matrix.transpose_mul, hK.eq, Matrix.transpose_zero] using
      congrArg Matrix.transpose hKG
  constructor
  · intro i j
    simpa only [← Matrix.mul_assoc, Matrix.neg_apply, hF0, hKG, hGTK,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.zero_apply, neg_zero] using
      (hasDerivAt_mul_apply hKF hFTK i j).neg
  · have hGram (i j : Fin n) : HasDerivAt (fun s => ((F s)ᵀ * F s) i j)
        ((Δᵀ * G + Gᵀ * Δ) i j) 0 :=
      by simpa only [hF0] using hasDerivAt_mul_apply hFT hF i j
    have hGap (i j : Fin n) : HasDerivAt (fun s => (q • A - (F s)ᵀ * F s) i j)
        ((-(Δᵀ * G + Gᵀ * Δ)) i j) 0 := by
      simpa only [Matrix.sub_apply, zero_sub, Matrix.neg_apply] using
        (hasDerivAt_const (0 : ℝ) ((q • A) i j)).sub (hGram i j)
    intro i j
    simpa only [hF0, hKG, Matrix.zero_mul, add_zero] using
      hasDerivAt_mul_apply hKF hGap i j

end HebbianPCA
