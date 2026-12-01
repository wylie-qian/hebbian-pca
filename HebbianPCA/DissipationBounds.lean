import HebbianPCA.Model
import Mathlib.Analysis.Matrix
import Mathlib.Tactic.NoncommRing

/-! Quantitative velocity and inverse-gradient bounds for the compressed equations. -/

open scoped BigOperators Matrix

namespace HebbianPCA

variable {a b d r n : ℕ}

private theorem entry_sq_le_sum_sq (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 :=
  (Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m))
      (Finset.mem_univ i))

private theorem matrix_mul_entry_norm_le (X : Weight a b) (Y : Weight b d) {x y : ℝ}
    (hx : ∀ i j, ‖X i j‖ ≤ x) (hy : ∀ i j, ‖Y i j‖ ≤ y) (i : Fin a) (j : Fin d) :
    ‖(X * Y) i j‖ ≤ (b : ℝ) * x * y := by
  rw [Matrix.mul_apply]
  calc
    ‖∑ l, X i l * Y l j‖ ≤ ∑ l, ‖X i l * Y l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin b, x * y := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul (hx i l) (hy l j) (norm_nonneg _) ((norm_nonneg _).trans (hx i l))
    _ = (b : ℝ) * x * y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Bounds in independently measured entry coordinates give a speed bound linear in the
residual of the compressed equations and in the feedforward forcing. -/
theorem strictSlowVelocity_norm_le (HY E : Weight r n) (A : Weight n n) (N S : Weight r r)
    {cA cN cS e : ℝ} (hcA : 0 ≤ cA) (he : 0 ≤ e)
    (hA : ∀ i j, ‖A i j‖ ≤ cA) (hN : ∀ i j, ‖N i j‖ ≤ cN)
    (hS : ∀ i j, ‖S i j‖ ≤ cS) (hE : ∀ i j, ‖E i j‖ ≤ e) :
    ‖((fun i j => ((-2 : ℝ) • (HY * A) + E) i j),
        (fun i j => ((4 : ℝ) • (N * N - S * S)) i j))‖ ≤
      max (2 * (n : ℝ) * cA) (4 * (r : ℝ) * (cN + cS)) *
        Real.sqrt ((∑ i, ∑ j, HY i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2)) + e := by
  let g := Real.sqrt ((∑ i, ∑ j, HY i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2))
  let L := max (2 * (n : ℝ) * cA) (4 * (r : ℝ) * (cN + cS))
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hL : 0 ≤ L := (by positivity : 0 ≤ 2 * (n : ℝ) * cA).trans (le_max_left _ _)
  have hgY (i j) : ‖HY i j‖ ≤ g := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((entry_sq_le_sum_sq HY i j).trans (le_add_of_nonneg_right (by positivity)))
  have hgT (i j) : ‖(N - S) i j‖ ≤ g := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((entry_sq_le_sum_sq (N - S) i j).trans (le_add_of_nonneg_left (by positivity)))
  have hSq : N * N - S * S = N * (N - S) + (N - S) * S := by noncomm_ring
  have hTotal : 0 ≤ L * g + e := by positivity
  change _ ≤ L * g + e
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro j
    change ‖((-2 : ℝ) • (HY * A) + E) i j‖ ≤ L * g + e
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ ≤ 2 * ‖(HY * A) i j‖ + ‖E i j‖ := by
        simpa only [norm_mul, norm_neg, Real.norm_ofNat] using
          norm_add_le ((-2 : ℝ) * (HY * A) i j) (E i j)
      _ ≤ 2 * ((n : ℝ) * g * cA) + e :=
        add_le_add (mul_le_mul_of_nonneg_left (matrix_mul_entry_norm_le HY A hgY hA i j) (by norm_num))
          (hE i j)
      _ = (2 * (n : ℝ) * cA) * g + e := by ring
      _ ≤ L * g + e := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hg) _
  · apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro j
    change ‖((4 : ℝ) • (N * N - S * S)) i j‖ ≤ L * g + e
    simp only [hSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_ofNat, Matrix.add_apply]
    calc
      _ ≤ 4 * (‖(N * (N - S)) i j‖ + ‖((N - S) * S) i j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 4 * ((r : ℝ) * cN * g + (r : ℝ) * g * cS) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (matrix_mul_entry_norm_le N (N - S) hN hgT i j)
            (matrix_mul_entry_norm_le (N - S) S hgT hS i j)) (by norm_num)
      _ = (4 * (r : ℝ) * (cN + cS)) * g := by ring
      _ ≤ L * g + e := (mul_le_mul_of_nonneg_right (le_max_right _ _) hg).trans
        (le_add_of_nonneg_right he)

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

private theorem frobenius_norm_sq_eq_entries (X : Weight a b) : ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  have h : ‖X‖ = Real.sqrt (∑ i, ∑ j, X i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sq_sqrt (by positivity)]

/-- Uniform bounds on the inverse roots turn the normalized-defect gradient into a
bounded multiple of the gap between the roots. -/
theorem inverse_difference_smul_frobenius_sq_le
    (c : ℝ) {N S : Weight r r} (hN : N.PosDef) (hS : S.PosDef) {bN bS : ℝ}
    (hNcap : (∑ i, ∑ j, (N⁻¹) i j ^ 2) ≤ bN)
    (hScap : (∑ i, ∑ j, (S⁻¹) i j ^ 2) ≤ bS) :
    (∑ i, ∑ j, (c • (N⁻¹ - S⁻¹)) i j ^ 2) ≤
      c ^ 2 * bN * bS * (∑ i, ∑ j, (N - S) i j ^ 2) := by
  have hInv : N⁻¹ - S⁻¹ = -(N⁻¹ * (N - S) * S⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul N hN.det_pos.ne'.isUnit,
      one_mul, Matrix.mul_nonsing_inv_cancel_right S _ hS.det_pos.ne'.isUnit, neg_sub]
  have hProd : ‖N⁻¹ * (N - S) * S⁻¹‖ ≤ ‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖ :=
    (Matrix.frobenius_norm_mul (N⁻¹ * (N - S)) S⁻¹).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul N⁻¹ (N - S)) (norm_nonneg _))
  have hNorm : ‖c • (N⁻¹ - S⁻¹)‖ ≤ |c| * (‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖) := by
    rw [hInv, norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hProd (abs_nonneg _)
  rw [← frobenius_norm_sq_eq_entries] at hNcap hScap
  have hbN : 0 ≤ bN := (sq_nonneg _).trans hNcap
  rw [← frobenius_norm_sq_eq_entries, ← frobenius_norm_sq_eq_entries (N - S)]
  calc
    _ ≤ (|c| * (‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖)) ^ 2 := by gcongr
    _ = c ^ 2 * ‖N⁻¹‖ ^ 2 * ‖S⁻¹‖ ^ 2 * ‖N - S‖ ^ 2 := by
      simp only [mul_pow, sq_abs]
      ring
    _ ≤ _ := by gcongr

end Frobenius

end HebbianPCA
