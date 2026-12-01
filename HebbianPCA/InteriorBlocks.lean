import HebbianPCA.InteriorInstability
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Matrix.Notation

/-! The selected and complementary blocks of the interior linearization. -/

open Filter Set
open scoped Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

private theorem hasDerivAt_matrix_mul_entry {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {P : Weight a b} {Q : Weight b c}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (P i j) 0)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Q i j) 0) (i : Fin a) (j : Fin c) :
    HasDerivAt (fun s => (X s * Y s) i j) ((P * Y 0 + X 0 * Q) i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)

private theorem hasDerivAt_filters_along_line {W X : Weight k n} {M Y : Weight k k}
    (hM : M.PosDef) (i : Fin k) (j : Fin n) :
    HasDerivAt (fun s : ℝ => filters (W + s • X) (M + s • Y) i j)
      ((M⁻¹ * (X - Y * filters W M)) i j) 0 := by
  let F := filters W M
  let L (s : ℝ) := M + s • Y
  have hL0 : L 0 = M := by simp [L]
  have hCont : Continuous L := by
    refine continuous_matrix fun a b => ?_
    simpa only [L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous (fun s : ℝ => M a b + s * Y a b))
  have hDet : ∀ᶠ s in 𝓝 (0 : ℝ), (L s).det ≠ 0 :=
    hCont.matrix_det.continuousAt.eventually_ne (by simpa only [hL0] using hM.det_pos.ne')
  have hRingInverse : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  have hInv0 : ContinuousAt (fun s => (L s)⁻¹) 0 :=
    (continuousAt_matrix_inv (L 0) (by
      rw [hRingInverse, hL0]
      exact continuousAt_inv₀ hM.det_pos.ne')).comp
      hCont.continuousAt
  let P (s : ℝ) := (L s)⁻¹ * (X - Y * F)
  have hP : ContinuousAt (fun s => P s i j) 0 := by
    have hc : Continuous (fun N : Weight k k => (N * (X - Y * F)) i j) :=
      ((continuous_apply j).comp (continuous_apply i)).comp
        (continuous_id.matrix_mul continuous_const)
    exact hc.continuousAt.comp hInv0
  have hFactor : ∀ᶠ s : ℝ in 𝓝 0, filters (W + s • X) (L s) = F + s • P s := by
    filter_upwards [hDet] with s hs
    have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hM.det_pos.ne'.isUnit
    have hSplit : W + s • X = L s * F + s • (X - Y * F) := by
      simp only [L, Matrix.add_mul, Matrix.smul_mul, hMF, smul_sub]
      abel
    rw [filters, hSplit, Matrix.mul_add, Matrix.mul_smul,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hs)]
  have hRate : HasDerivAt (fun s : ℝ => F i j + s * P s i j) (P 0 i j) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine hP.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    simp only [zero_add, zero_mul, add_zero, add_sub_cancel_left, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hEq : (fun s : ℝ => filters (W + s • X) (L s) i j) =ᶠ[𝓝 0]
      (fun s : ℝ => F i j + s * P s i j) := by
    filter_upwards [hFactor] with s hs
    rw [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [P, hL0] using hRate.congr_of_eventuallyEq hEq

/-- The full Jacobian at any positive definite state, evaluated on a perturbation in
the independent upper-triangular coordinates. -/
theorem coordinateField_jacobian_apply (τ : ℝ) (A : Weight n n) (p d : InitialCoordinates k n)
    (hp : (symOf p.2).PosDef) :
    let M := symOf p.2
    let F := filters (Matrix.of p.1) M
    let X := Matrix.of d.1
    let Y := symOf d.2
    let D := M⁻¹ * (X - Y * F)
    fderiv ℝ (coordinateField τ A) p d =
      (fun i j => ((2 : ℝ) • (D * A - X)) i j,
        fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) := by
  let W := Matrix.of p.1
  let M := symOf p.2
  let X := Matrix.of d.1
  let Y := symOf d.2
  let F := filters W M
  let D := M⁻¹ * (X - Y * F)
  let l := fun s : ℝ => p + s • d
  let Ws := fun s : ℝ => W + s • X
  let Ms := fun s : ℝ => M + s • Y
  let Fs := fun s : ℝ => filters (Ws s) (Ms s)
  have hW (s : ℝ) : Matrix.of (l s).1 = Ws s := rfl
  have hM (s : ℝ) : symOf (l s).2 = Ms s := by
    ext i j
    by_cases h : i ≤ j <;> simp [l, Ms, M, Y, symOf, h]
  have hF0 : Fs 0 = F := by simp [Fs, Ws, Ms, F]
  have hCov (s : ℝ) : (Ms s)⁻¹ * Ws s * A * (Ws s)ᵀ * (Ms s)⁻¹ =
      Fs s * A * (Fs s)ᵀ := by
    have hSym : (Ms s)ᵀ = Ms s := by rw [← hM]; exact (symOf_isSymm (l s).2).eq
    have hInv : ((Ms s)⁻¹)ᵀ = (Ms s)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSym]
    simp only [Fs, filters, Matrix.transpose_mul, hInv, Matrix.mul_assoc]
  have hFs (i : Fin k) (j : Fin n) : HasDerivAt (fun s => Fs s i j) (D i j) 0 :=
    hasDerivAt_filters_along_line hp i j
  have hAconst (i j : Fin n) : HasDerivAt (fun _ : ℝ => A i j) ((0 : Weight n n) i j) 0 :=
    hasDerivAt_const _ _
  have hFA (i : Fin k) (j : Fin n) : HasDerivAt (fun s => (Fs s * A) i j) ((D * A) i j) 0 := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul_entry hFs hAconst i j
  have hFF (i j : Fin k) : HasDerivAt (fun s => (Fs s * A * (Fs s)ᵀ) i j)
      ((D * A * Fᵀ + F * A * Dᵀ) i j) 0 := by
    simpa only [hF0] using hasDerivAt_matrix_mul_entry hFA (fun a b => hFs b a) i j
  have hPath : HasDerivAt (fun s : ℝ => coordinateField τ A (l s))
      (fun i j => ((2 : ℝ) • (D * A - X)) i j,
        fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) 0 := by
    have hFeed : HasDerivAt (fun s : ℝ => (coordinateField τ A (l s)).1)
        (fun i j => ((2 : ℝ) • (D * A - X)) i j) 0 := by
      refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
      have hx : HasDerivAt (fun s : ℝ => W i j + s * X i j) (X i j) 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) (X i j)).const_add (W i j)
      simpa only [coordinateField, hW, hM, rhsW, Ws, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul] using ((hFA i j).sub hx).const_mul 2
    have hLat : HasDerivAt (fun s : ℝ => (coordinateField τ A (l s)).2)
        (fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) 0 := by
      refine hasDerivAt_pi.mpr fun ij => ?_
      let i := ij.1.1
      let j := ij.1.2
      have hy : HasDerivAt (fun s : ℝ => M i j + s * Y i j) (Y i j) 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) (Y i j)).const_add (M i j)
      simpa only [coordinateField, hW, hM, rhsM, hCov, Ms, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, i, j] using ((hFF i j).sub hy).const_mul τ⁻¹
    exact hFeed.prodMk hLat
  have hl : HasDerivAt l d 0 := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hSmooth : HasFDerivAt (coordinateField τ A) (fderiv ℝ (coordinateField τ A) p) (l 0) := by
    simpa only [l, zero_smul, add_zero] using
      ((contDiffAt_coordinateField τ A p hp.det_pos.ne').hasStrictFDerivAt le_rfl).hasFDerivAt
  exact (hSmooth.comp_hasDerivAt 0 hl).unique hPath

/-- Resolve the Jacobian into the selected-subspace perturbation `X * Fᵀ` and the
complement `X - (X * Fᵀ) * F`. Only the selected perturbation couples to the lateral weights. -/
theorem coordinateField_jacobian_invariant_blocks {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) (p d : InitialCoordinates k n)
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2)) :
    let M := symOf p.2
    let F := filters (Matrix.of p.1) M
    let X := Matrix.of d.1
    let Y := symOf d.2
    let U := X * Fᵀ
    let V := X - U * F
    let L := M⁻¹ * (U - Y) * M
    let rate := fderiv ℝ (coordinateField τ A) p d
    let dW := Matrix.of rate.1
    let dM := symOf rate.2
    V * Fᵀ = 0 ∧
      dW * Fᵀ = (2 : ℝ) • (L - U) ∧
      dW - (dW * Fᵀ) * F = (2 : ℝ) • (M⁻¹ * V * A - V) ∧
      dM = τ⁻¹ • (L + Lᵀ - Y) := by
  let M := symOf p.2
  let F := filters (Matrix.of p.1) M
  let X := Matrix.of d.1
  let Y := symOf d.2
  let U := X * Fᵀ
  let V := X - U * F
  let L := M⁻¹ * (U - Y) * M
  let D := M⁻¹ * (X - Y * F)
  let rate := fderiv ℝ (coordinateField τ A) p d
  let dW := Matrix.of rate.1
  let dM := symOf rate.2
  have hp := heq.1
  obtain ⟨hFA, hGram⟩ := equilibrium_filter_identities hτ heq
  change F * A = M * F at hFA
  change F * Fᵀ = 1 at hGram
  have hMs : Mᵀ = M := (symOf_isSymm p.2).eq
  have hAF : A * Fᵀ = Fᵀ * M := by
    simpa only [Matrix.transpose_mul, hA.eq, hMs] using congrArg Matrix.transpose hFA
  have hProj : D * A * Fᵀ = L := by
    have hDF : D * Fᵀ = M⁻¹ * (U - Y) := by
      simp only [D, U, Matrix.mul_assoc M⁻¹ _ Fᵀ, Matrix.sub_mul, Matrix.mul_assoc Y F Fᵀ,
        hGram, Matrix.mul_one]
    rw [Matrix.mul_assoc D A Fᵀ, hAF, ← Matrix.mul_assoc D Fᵀ M, hDF]
  have hProjT : F * A * Dᵀ = Lᵀ := by
    rw [← hProj]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hW : dW = (2 : ℝ) • (D * A - X) := by
    change Matrix.of rate.1 = _
    rw [show rate = _ from coordinateField_jacobian_apply τ A p d hp]
    rfl
  have hSym : (τ⁻¹ • (L + Lᵀ - Y)).IsSymm := by
    change (τ⁻¹ • (L + Lᵀ - Y))ᵀ = _
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_transpose, show Yᵀ = Y from (symOf_isSymm d.2).eq, add_comm Lᵀ L]
  have hMrate : dM = τ⁻¹ • (L + Lᵀ - Y) := by
    change symOf rate.2 = _
    rw [show rate = _ from coordinateField_jacobian_apply τ A p d hp]
    change symOf (fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) = _
    rw [hProj, hProjT, symOf_restrict_upper hSym]
  have hSelected : dW * Fᵀ = (2 : ℝ) • (L - U) := by
    rw [hW, Matrix.smul_mul, Matrix.sub_mul, hProj]
  have hV : V * Fᵀ = 0 := by
    rw [show V = X - U * F from rfl, Matrix.sub_mul, Matrix.mul_assoc U F Fᵀ, hGram,
      Matrix.mul_one, sub_self]
  have hComplement : dW - (dW * Fᵀ) * F = (2 : ℝ) • (M⁻¹ * V * A - V) := by
    have hLF : L * F = M⁻¹ * ((U - Y) * F) * A := by
      simp only [L, Matrix.mul_assoc, ← hFA]
    have hDA : D * A - L * F = M⁻¹ * V * A := by
      rw [hLF, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      simp only [D, V, Matrix.sub_mul]
      abel
    rw [hSelected, hW, Matrix.smul_mul, ← smul_sub, Matrix.sub_mul, ← hDA]
    congr 1
    dsimp only [V]
    abel
  exact ⟨hV, hSelected, hComplement, hMrate⟩

/-- The internal block for a diagonal entry and its lateral coordinate. -/
noncomputable def diagonalSelectedBlock (τ : ℝ) : Weight 2 2 :=
  !![0, -2; 2 / τ, -3 / τ]

/-- The internal block for two transpose entries and the shared lateral coordinate. -/
noncomputable def offDiagonalSelectedBlock (τ r : ℝ) : Weight 3 3 :=
  !![2 * (r - 1), 0, -2 * r;
    0, 2 * (r⁻¹ - 1), -2 * r⁻¹;
    r / τ, r⁻¹ / τ, -(r + r⁻¹ + 1) / τ]

private theorem inverse_diagonal_of_pos (σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i) :
    (Matrix.diagonal σ)⁻¹ = Matrix.diagonal (fun i => (σ i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_mul, (hσ i).ne']
  · simp [Matrix.diagonal_mul, Matrix.one_apply, hij]

/-- In a diagonal lateral basis, each selected pair of entries gives a two- or
three-dimensional block, with no coupling to other pairs. -/
theorem selectedBlock_rates_in_diagonal_basis (τ : ℝ) (σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i)
    (X Y : Weight k k) (hY : Y.IsSymm) :
    let M := Matrix.diagonal σ
    let L := M⁻¹ * (X - Y) * M
    let dX := (2 : ℝ) • (L - X)
    let dY := τ⁻¹ • (L + Lᵀ - Y)
    (∀ i, ![dX i i, dY i i] = diagonalSelectedBlock τ *ᵥ ![X i i, Y i i]) ∧
      (∀ i j, i < j → ![dX i j, dX j i, dY i j] =
        offDiagonalSelectedBlock τ (σ j / σ i) *ᵥ ![X i j, X j i, Y i j]) := by
  let M := Matrix.diagonal σ
  let L := M⁻¹ * (X - Y) * M
  let dX := (2 : ℝ) • (L - X)
  let dY := τ⁻¹ • (L + Lᵀ - Y)
  have hL (i j : Fin k) : L i j = (σ j / σ i) * (X i j - Y i j) := by
    simp only [L, M, inverse_diagonal_of_pos σ hσ, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.sub_apply, div_eq_mul_inv]
    ring
  have hDiag (i : Fin k) : L i i = X i i - Y i i := by
    rw [hL, div_self (hσ i).ne', one_mul]
  change (∀ i, _ = _) ∧ (∀ i j, i < j → _)
  constructor
  · intro i
    change ![dX i i, dY i i] = _
    funext a
    simp only [dX, dY, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, hDiag]
    fin_cases a <;> simp [diagonalSelectedBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      div_eq_mul_inv]
    all_goals ring
  · intro i j _
    change ![dX i j, dX j i, dY i j] = _
    funext a
    simp only [dX, dY, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, hL, hY.apply i j]
    fin_cases a <;>
      simp [offDiagonalSelectedBlock, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, inv_div, div_eq_mul_inv] <;> ring

private theorem orthogonal_conjugate_mul (Q X Y : Weight k k) (hQ : Q * Qᵀ = 1) :
    Qᵀ * (X * Y) * Q = (Qᵀ * X * Q) * (Qᵀ * Y * Q) := by
  calc
    _ = Qᵀ * (X * (Q * Qᵀ) * Y) * Q := by rw [hQ, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem orthogonal_conjugate_inverse {Q M : Weight k k}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hM : M.PosDef) :
    (Qᵀ * M * Q)⁻¹ = Qᵀ * M⁻¹ * Q := by
  apply Matrix.inv_eq_right_inv
  rw [← orthogonal_conjugate_mul _ _ _ hRight, Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit,
    Matrix.mul_one, hLeft]

/-- The selected blocks transform by orthogonal conjugacy to the diagonal lateral basis. -/
theorem selectedBlock_rates_under_orthogonal_change (τ : ℝ) {Q M : Weight k k}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hM : M.PosDef)
    {σ : Fin k → ℝ} (hDiag : Qᵀ * M * Q = Matrix.diagonal σ) (X Y : Weight k k) :
    let L := M⁻¹ * (X - Y) * M
    let X' := Qᵀ * X * Q
    let Y' := Qᵀ * Y * Q
    let D := Matrix.diagonal σ
    let L' := D⁻¹ * (X' - Y') * D
    Qᵀ * ((2 : ℝ) • (L - X)) * Q = (2 : ℝ) • (L' - X') ∧
      Qᵀ * (τ⁻¹ • (L + Lᵀ - Y)) * Q = τ⁻¹ • (L' + (L')ᵀ - Y') := by
  let C (P : Weight k k) := Qᵀ * P * Q
  let L := M⁻¹ * (X - Y) * M
  let D := Matrix.diagonal σ
  let L' := D⁻¹ * (C X - C Y) * D
  have hMul (P R : Weight k k) : C (P * R) = C P * C R :=
    orthogonal_conjugate_mul _ _ _ hRight
  have hSub (P R : Weight k k) : C (P - R) = C P - C R := by
    simp only [C, Matrix.mul_sub, Matrix.sub_mul]
  have hAdd (P R : Weight k k) : C (P + R) = C P + C R := by
    simp only [C, Matrix.mul_add, Matrix.add_mul]
  have hSmul (a : ℝ) (P : Weight k k) : C (a • P) = a • C P := by
    simp only [C, Matrix.mul_smul, Matrix.smul_mul]
  have hTranspose (P : Weight k k) : C Pᵀ = (C P)ᵀ := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD : C M = D := hDiag
  have hInverse : C M⁻¹ = D⁻¹ := by
    rw [← hD]
    exact (orthogonal_conjugate_inverse hLeft hRight hM).symm
  have hL : C L = L' := by simp only [L, L', hMul, hSub, hD, hInverse]
  change C ((2 : ℝ) • (L - X)) = (2 : ℝ) • (L' - C X) ∧
    C (τ⁻¹ • (L + Lᵀ - Y)) = τ⁻¹ • (L' + (L')ᵀ - C Y)
  simp only [hSmul, hSub, hAdd, hTranspose, hL, and_self]

/-- In orthogonal eigenbases of the lateral matrix and covariance, the complementary
block acts entrywise with eigenvalues `2 * (ρ j / σ i - 1)`. -/
theorem complementaryBlock_rates_under_orthogonal_changes {Q M : Weight k k} {P A : Weight n n}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hInput : P * Pᵀ = 1) (hM : M.PosDef)
    {σ : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) {ρ : Fin n → ℝ}
    (hDiagM : Qᵀ * M * Q = Matrix.diagonal σ) (hDiagA : Pᵀ * A * P = Matrix.diagonal ρ)
    (V : Weight k n) (i : Fin k) (j : Fin n) :
    (Qᵀ * ((2 : ℝ) • (M⁻¹ * V * A - V)) * P) i j =
      (2 * (ρ j / σ i - 1)) * (Qᵀ * V * P) i j := by
  have hInverse : Qᵀ * M⁻¹ * Q = (Matrix.diagonal σ)⁻¹ := by
    rw [← hDiagM]
    exact (orthogonal_conjugate_inverse hLeft hRight hM).symm
  have hProd : Qᵀ * (M⁻¹ * V * A) * P =
      (Qᵀ * M⁻¹ * Q) * (Qᵀ * V * P) * (Pᵀ * A * P) := by
    calc
      _ = Qᵀ * (M⁻¹ * (Q * Qᵀ) * V * (P * Pᵀ) * A) * P := by
        rw [hRight, hInput, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hProd,
    hInverse, hDiagA, inverse_diagonal_of_pos σ hσ]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, div_eq_mul_inv]
  ring

private theorem quadratic_factors_of_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hdisc : 0 < b ^ 2 - 4 * c) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧
      ∀ z : ℝ, z ^ 2 + b * z + c = (z - lo) * (z - hi) := by
  let d := Real.sqrt (b ^ 2 - 4 * c)
  have hd : 0 < d := Real.sqrt_pos.2 hdisc
  have hd2 : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc.le
  have hlt : d < b := lt_of_mul_self_lt_mul_self₀ hb.le (by nlinarith only [hd2, hc])
  refine ⟨(-b - d) / 2, (-b + d) / 2, by linarith, by linarith, fun z => ?_⟩
  nlinarith only [hd2]

/-- The diagonal internal block has two distinct negative eigenvalues. -/
theorem diagonalSelectedBlock_det_factors {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧
      ∀ z : ℝ, (z • (1 : Weight 2 2) - diagonalSelectedBlock τ).det = (z - lo) * (z - hi) := by
  have hdisc : 0 < (3 / τ) ^ 2 - 4 * (4 / τ) := by
    have h : (3 / τ) ^ 2 - 4 * (4 / τ) = (9 - 16 * τ) / τ ^ 2 := by
      field_simp [hτ.ne']
      ring
    rw [h]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨lo, hi, hlo, hhi, hFactor⟩ := quadratic_factors_of_pos
    (div_pos (by norm_num) hτ) (div_pos (by norm_num) hτ) hdisc
  refine ⟨lo, hi, hlo, hhi, fun z => ?_⟩
  rw [← hFactor]
  simp [diagonalSelectedBlock, Matrix.det_fin_two, Matrix.one_apply, div_eq_mul_inv]
  ring

/-- The off-diagonal internal block has a zero eigenvalue and two distinct negative
eigenvalues. The factorization holds at the timescale endpoint. -/
theorem offDiagonalSelectedBlock_det_factors {τ r : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hr : 0 < r) : ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧ ∀ z : ℝ,
      (z • (1 : Weight 3 3) - offDiagonalSelectedBlock τ r).det = z * ((z - lo) * (z - hi)) := by
  let ε := 1 - 2 * τ
  let s := r + r⁻¹
  let u := ε * s + 4 * τ
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hs : 0 < s := add_pos hr (inv_pos.mpr hr)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (mul_nonneg hε hs.le) (by positivity)
  have hdisc : 0 < ((u + 1) / τ) ^ 2 - 4 * (2 * u / τ) := by
    have h : ((u + 1) / τ) ^ 2 - 4 * (2 * u / τ) =
        ((ε * s + 1) ^ 2 + 8 * τ * ε) / τ ^ 2 := by
      dsimp only [u, ε]
      field_simp [hτ.ne']
      ring
    rw [h]
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by positivity)) (by positivity))
      (by positivity)
  obtain ⟨lo, hi, hlo, hhi, hFactor⟩ := quadratic_factors_of_pos
    (div_pos (by positivity : 0 < u + 1) hτ) (div_pos (by positivity : 0 < 2 * u) hτ) hdisc
  refine ⟨lo, hi, hlo, hhi, fun z => ?_⟩
  rw [← hFactor]
  simp [offDiagonalSelectedBlock, Matrix.det_fin_three, Matrix.one_apply, u, ε, s]
  field_simp [hτ.ne', hr.ne']
  ring

private theorem eigenbasis_of_distinct_determinant_roots {d : ℕ} [Nonempty (Fin d)]
    (B : Weight d d) (e : Fin d → ℝ) (he : Function.Injective e)
    (hdet : ∀ i, (e i • (1 : Weight d d) - B).det = 0) :
    ∃ b : Basis (Fin d) ℝ (Fin d → ℝ), ∀ i, B *ᵥ b i = e i • b i := by
  classical
  have hEigens (i : Fin d) : ∃ v : Fin d → ℝ,
      Module.End.HasEigenvector (Matrix.toLin' B) (e i) v := by
    let L := Matrix.toLin' (e i • (1 : Weight d d) - B)
    have h0 : LinearMap.det L = 0 := by
      dsimp only [L]
      rw [LinearMap.det_toLin', hdet]
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hzero : (e i • (1 : Weight d d) - B) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hzero
    exact ⟨v, Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hzero).symm, hvne⟩
  choose v hv using hEigens
  have hLI := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' B) e he v hv
  have hc : Fintype.card (Fin d) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Fintype.card_fin, Module.finrank_fin_fun]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hLI hc, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (hv i).apply_eq_smul

/-- The diagonal selected block has a real eigenbasis with strictly negative rates. -/
theorem diagonalSelectedBlock_has_eigenbasis {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) :
    ∃ (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)) (e : Fin 2 → ℝ),
      (∀ i, e i < 0) ∧ ∀ i, diagonalSelectedBlock τ *ᵥ b i = e i • b i := by
  obtain ⟨lo, hi, hlo, hhi, hdet⟩ := diagonalSelectedBlock_det_factors hτ hhalf
  let e : Fin 2 → ℝ := ![lo, hi]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [e, hlo.ne, hlo.ne'] at h ⊢
  have hroots (i : Fin 2) : (e i • (1 : Weight 2 2) - diagonalSelectedBlock τ).det = 0 := by
    rw [hdet]
    fin_cases i <;> simp [e]
  obtain ⟨b, hb⟩ := eigenbasis_of_distinct_determinant_roots _ e he hroots
  refine ⟨b, e, fun i => ?_, hb⟩
  fin_cases i <;> simp [e, hlo.trans hhi, hhi]

/-- The off-diagonal selected block has a real eigenbasis with two negative rates
and one zero rate. -/
theorem offDiagonalSelectedBlock_has_eigenbasis {τ r : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hr : 0 < r) : ∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (e : Fin 3 → ℝ),
      e 0 < 0 ∧ e 1 < 0 ∧ e 2 = 0 ∧ ∀ i, offDiagonalSelectedBlock τ r *ᵥ b i = e i • b i := by
  obtain ⟨lo, hi, hlo, hhi, hdet⟩ := offDiagonalSelectedBlock_det_factors hτ hhalf hr
  have hlo0 := hlo.trans hhi
  let e : Fin 3 → ℝ := ![lo, hi, 0]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [e, hlo.ne, hlo.ne', hlo0.ne, hlo0.ne',
      hhi.ne, hhi.ne'] at h ⊢
  have hroots (i : Fin 3) : (e i • (1 : Weight 3 3) - offDiagonalSelectedBlock τ r).det = 0 := by
    rw [hdet]
    fin_cases i <;> simp [e]
  obtain ⟨b, hb⟩ := eigenbasis_of_distinct_determinant_roots _ e he hroots
  exact ⟨b, e, hlo0, hhi, rfl, hb⟩

end HebbianPCA
