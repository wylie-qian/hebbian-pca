import HebbianPCA.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform upper bounds for the synaptic weights using trace of the lateral cube. -/

open Set
open scoped BigOperators Matrix

namespace HebbianPCA

variable {k n : ℕ}

private theorem hasDerivWithinAt_trace {X : ℝ → Weight k k} {X' : Weight k k}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (X u)) (Matrix.trace X') s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hX i i

private theorem trace_cube_leibniz (τ : ℝ) (A : Weight n n) (W : Weight k n)
    {M : Weight k k} (hM : M.PosDef) :
    let R := rhsM τ A W M
    Matrix.trace ((R * M + M * R) * M + (M * M) * R) =
      (3 * τ⁻¹) * (Matrix.trace (W * A * Wᵀ) - Matrix.trace (M * M * M)) := by
  let Q := W * A * Wᵀ
  let R := rhsM τ A W M
  change Matrix.trace ((R * M + M * R) * M + (M * M) * R) =
    (3 * τ⁻¹) * (Matrix.trace Q - Matrix.trace (M * M * M))
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hCancel : M * (M⁻¹ * Q * M⁻¹) * M = Q := by
    rw [Matrix.mul_assoc M⁻¹ Q M⁻¹, Matrix.mul_nonsing_inv_cancel_left M _ hdet,
      Matrix.nonsing_inv_mul_cancel_right M Q hdet]
  have hSandwich : M * R * M = τ⁻¹ • (Q - M * M * M) := by
    change M * (τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)) * M = _
    rw [show M⁻¹ * W * A * Wᵀ * M⁻¹ = M⁻¹ * Q * M⁻¹ by simp only [Q, Matrix.mul_assoc]]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hCancel]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_cycle R M M,
    ← Matrix.trace_mul_cycle M R M, hSandwich, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  ring

/-- The three noncommuting terms in the lateral-cube derivative have identical traces. -/
theorem IsSolution.hasDerivWithinAt_trace_lateral_cube {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Matrix.trace (M s * M s * M s))
      ((3 * τ⁻¹) * (Matrix.trace (W t * A * (W t)ᵀ) - Matrix.trace (M t * M t * M t)))
      (Ici 0) t := by
  obtain ⟨hM, _, hd⟩ := h t ht
  rw [← trace_cube_leibniz τ A (W t) hM]
  exact hasDerivWithinAt_trace
    (hasDerivWithinAt_matrix_mul_apply (hasDerivWithinAt_matrix_mul_apply hd hd) hd)

private theorem trace_nonneg {P : Weight k k} (hP : P.PosSemidef) : 0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hP.2 (Pi.single i 1)

private theorem trace_pow_eigenvalues {M : Weight k k} (hM : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i, (hM.eigenvalues i) ^ p := by
  let U : Weight k k := hM.eigenvectorUnitary
  let E := Matrix.diagonal hM.eigenvalues
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * star U = 1 := unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hSpec : M = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E] using hM.spectral_theorem
  have hc : SemiconjBy U E M := by
    change U * E = M * U
    rw [hSpec, Matrix.mul_assoc (U * E) (star U) U, hU, Matrix.mul_one]
  have hp : M ^ p = U * E ^ p * star U := by
    have hp := congrArg (fun X : Weight k k => X * star U) (hc.pow_right p).eq
    change U * E ^ p * star U = M ^ p * U * star U at hp
    rw [Matrix.mul_assoc (M ^ p) U (star U), hU', Matrix.mul_one] at hp
    exact hp.symm
  rw [hp, Matrix.trace_mul_cycle U (E ^ p) (star U), hU, Matrix.one_mul]
  simp only [E, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]

private theorem quad_sub_cube_le_cube {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x ^ 2 - x ^ 3 ≤ a ^ 3 := by
  by_cases h : x ≤ a
  · have h₁ : a * x ^ 2 ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) ha
    nlinarith only [h₁, pow_nonneg hx 3]
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr (le_of_not_ge h))
    nlinarith only [h₁, pow_nonneg ha 3]

private theorem trace_quad_sub_cube_le {M : Weight k k} (hM : M.PosDef) {a : ℝ} (ha : 0 ≤ a) :
    a * Matrix.trace (M * M) - Matrix.trace (M * M * M) ≤ (k : ℝ) * a ^ 3 := by
  rw [← pow_two, ← show M ^ 3 = M ^ 2 * M from pow_succ M 2, trace_pow_eigenvalues hM.isHermitian,
    trace_pow_eigenvalues hM.isHermitian, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i _ => quad_sub_cube_le_cube ha (hM.eigenvalues_pos i).le :
      (∑ i : Fin k, (a * (hM.isHermitian.eigenvalues i) ^ 2 - (hM.isHermitian.eigenvalues i) ^ 3)) ≤
      ∑ _ : Fin k, a ^ 3)

private theorem trace_square_nonneg {M : Weight k k} (hM : M.PosDef) :
    0 ≤ Matrix.trace (M * M) := by
  rw [← pow_two, trace_pow_eigenvalues hM.isHermitian]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_cube_nonneg {M : Weight k k} (hM : M.PosDef) :
    0 ≤ Matrix.trace (M * M * M) := by
  rw [← pow_two, ← show M ^ 3 = M ^ 2 * M from pow_succ M 2, trace_pow_eigenvalues hM.isHermitian]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_pos i).le 3

private theorem trace_covariance_le {b : ℝ} {A : Weight n n}
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) (W : Weight k n) :
    Matrix.trace (W * A * Wᵀ) ≤ b * Matrix.trace (W * Wᵀ) := by
  have hs := trace_nonneg (hcap.mul_mul_conjTranspose_same W)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg] using hs

private theorem trace_gram_eq_trace_defect (τ : ℝ) (W : Weight k n) (M : Weight k k) :
    Matrix.trace (W * Wᵀ) = Matrix.trace (defect τ W M) + (2 * τ) * Matrix.trace (M * M) := by
  simp only [defect, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]

/-- A trace energy combining the lateral cube and the defect. -/
def traceBoundEnergy (τ b : ℝ) (W : Weight k n) (M : Weight k k) : ℝ :=
  τ * Matrix.trace (M * M * M) + b * Matrix.trace (defect τ W M)

/-- The derivative of the trace energy after substituting the matrix ODE. -/
def traceBoundRate (τ b : ℝ) (A : Weight n n) (W : Weight k n) (M : Weight k k) : ℝ :=
  3 * (Matrix.trace (W * A * Wᵀ) - Matrix.trace (M * M * M)) +
  b * (-4 * Matrix.trace (defect τ W M) + (4 * (1 - 2 * τ)) * Matrix.trace (M * M))

theorem IsSolution.hasDerivWithinAt_trace_bound_energy {τ : ℝ} (hτ : τ ≠ 0) (b : ℝ)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => traceBoundEnergy τ b (W s) (M s))
      (traceBoundRate τ b A (W t) (M t)) (Ici 0) t := by
  have hd := hasDerivWithinAt_trace (h.hasDerivWithinAt_defect hτ hA ht)
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hd
  have hc : τ * (3 * τ⁻¹) = 3 := by field_simp
  convert ((h.hasDerivWithinAt_trace_lateral_cube ht).const_mul τ).add (hd.const_mul b) using 1
  rw [traceBoundRate, ← mul_assoc τ (3 * τ⁻¹), hc]

/-- The derivative plus the energy has a uniform upper bound for `0 < τ ≤ 1 / 2`. -/
theorem trace_bound_rate_add_energy_le {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 ≤ b) {A : Weight n n} (hcap : (b • (1 : Weight n n) - A).PosSemidef)
    (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    traceBoundRate τ b A W M + traceBoundEnergy τ b W M ≤ (k : ℝ) * (4 * b) ^ 3 := by
  have htr := trace_covariance_le hcap W
  rw [trace_gram_eq_trace_defect τ W M] at htr
  have hPoly := trace_quad_sub_cube_le hM (show 0 ≤ 4 * b by positivity)
  have hy := mul_nonneg (mul_nonneg hb (show 0 ≤ 2 * τ by positivity)) (trace_square_nonneg hM)
  have hz := mul_nonneg (show 0 ≤ 2 - τ by linarith) (trace_cube_nonneg hM)
  unfold traceBoundRate traceBoundEnergy
  nlinarith only [htr, hPoly, hy, hz]

private theorem exp_comparison {E E' : ℝ → ℝ} {C : ℝ}
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t)
    (hRate : ∀ t, 0 ≤ t → E' t + E t ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ C + |E 0 - C| := by
  let H := fun s => Real.exp s * (E s - C)
  let H' := fun s => Real.exp s * (E' s + E s - C)
  have hH (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt H (H' s) (Ici 0) s := by
    convert (Real.hasDerivAt_exp s).hasDerivWithinAt.mul ((hE s hs).sub_const C) using 1
    dsimp only [H']
    ring
  have ha : AntitoneOn H (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hH s hs).continuousWithinAt)
    (fun s hs => (hH s (interior_subset hs)).mono interior_subset)
    (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
      (sub_nonpos.mpr (hRate s (interior_subset hs))))
  have hp := ha (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici) ht ht
  change Real.exp t * (E t - C) ≤ Real.exp 0 * (E 0 - C) at hp
  rw [Real.exp_zero, one_mul] at hp
  have hu := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-t)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hu
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have habs := (mul_le_mul_of_nonneg_left (le_abs_self (E 0 - C)) (Real.exp_pos (-t)).le).trans
    (mul_le_of_le_one_left (abs_nonneg (E 0 - C)) he)
  linarith only [hu, habs]

private theorem trace_bound_energy_upper {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 ≤ b) {A : Weight n n} (hA : A.IsSymm)
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let C := (k : ℝ) * (4 * b) ^ 3
    traceBoundEnergy τ b (W t) (M t) ≤ C + |traceBoundEnergy τ b (W 0) (M 0) - C| :=
  exp_comparison (fun _ hs => h.hasDerivWithinAt_trace_bound_energy hτ.ne' b hA hs)
    (fun s hs => trace_bound_rate_add_energy_le hτ hhalf hb hcap (W s) (h s hs).1) ht

private theorem trace_defect_lower {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    -|Matrix.trace (defect τ (W 0) (M 0))| ≤ Matrix.trace (defect τ (W t) (M t)) := by
  let d := Matrix.trace (defect τ (W 0) (M 0))
  let e := Real.exp (-(2 / τ * t))
  have hd := trace_nonneg (h.defect_lower_bound hτ hhalf hA ht)
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at hd
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (div_nonneg (by norm_num) hτ.le) ht))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have hl : -|d| ≤ e * (-|d|) := by
    have hu := mul_le_of_le_one_left (abs_nonneg d) he
    rw [mul_neg]
    exact neg_le_neg hu
  exact hl.trans ((mul_le_mul_of_nonneg_left (neg_abs_le d) he₀).trans hd)

/-- A scalar covariance cap gives a common time-independent upper bound on the two Gram traces. -/
theorem IsSolution.uniform_gram_trace_bound_of_cap {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 < b) {A : Weight n n} (hA : A.IsSymm)
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      Matrix.trace (W t * (W t)ᵀ) + Matrix.trace (M t * M t) ≤ C := by
  let C₀ := (k : ℝ) * (4 * b) ^ 3
  let B := C₀ + |traceBoundEnergy τ b (W 0) (M 0) - C₀|
  let d₀ := Matrix.trace (defect τ (W 0) (M 0))
  let Y := (k : ℝ) + (B + b * |d₀|) / τ
  have hB : 0 ≤ B := by dsimp only [B, C₀]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  refine ⟨B / b + (1 + 2 * τ) * Y, by positivity, ?_⟩
  intro t ht
  let d := Matrix.trace (defect τ (W t) (M t))
  let y := Matrix.trace (M t * M t)
  let z := Matrix.trace (M t * M t * M t)
  have hE : τ * z + b * d ≤ B := trace_bound_energy_upper hτ hhalf hb.le hA hcap h ht
  have hfloor : -|d₀| ≤ d := trace_defect_lower hτ hhalf hA h ht
  have hz : 0 ≤ z := trace_cube_nonneg (h t ht).1
  have hz_upper : z ≤ (B + b * |d₀|) / τ := by
    apply (le_div_iff₀ hτ).2
    nlinarith only [hE, mul_le_mul_of_nonneg_left hfloor hb.le]
  have hy : y ≤ Y := by
    have hCube : y - z ≤ (k : ℝ) := by
      simpa only [one_mul, one_pow, mul_one] using
        trace_quad_sub_cube_le (h t ht).1 (show (0 : ℝ) ≤ 1 from zero_le_one)
    dsimp only [Y]
    linarith only [hCube, hz_upper]
  have hd : d ≤ B / b := by
    apply (le_div_iff₀ hb).2
    nlinarith only [hE, mul_nonneg hτ.le hz]
  rw [trace_gram_eq_trace_defect τ (W t) (M t)]
  change d + (2 * τ) * y + y ≤ B / b + (1 + 2 * τ) * Y
  calc
    _ ≤ B / b + (2 * τ) * Y + Y :=
      add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hy (by positivity))) hy
    _ = _ := by ring

private theorem exists_covariance_cap {A : Weight n n} (hA : A.PosSemidef) :
    ∃ b : ℝ, 0 < b ∧ (b • (1 : Weight n n) - A).PosSemidef := by
  let e := hA.isHermitian.eigenvalues
  let b := 1 + ∑ i, e i
  let U : Weight n n := hA.isHermitian.eigenvectorUnitary
  let E := Matrix.diagonal e
  have he (i : Fin n) : 0 ≤ e i := hA.eigenvalues_nonneg i
  have hSpec : A = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E, e] using hA.isHermitian.spectral_theorem
  have hU : U * star U = 1 := unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => he i)
  refine ⟨b, hb, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => b - e i)).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ?_
    have hi : e i ≤ ∑ j, e j := Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)
    dsimp only [b]
    linarith only [hi]
  have hDiag_eq : Matrix.diagonal (fun i => b - e i) = b • (1 : Weight n n) - E := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hPos := hDiag.mul_mul_conjTranspose_same U
  rwa [hDiag_eq, ← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU, ← hSpec] at hPos

/-- Every global solution in the stated timescale range has uniformly bounded squared Frobenius
norms of both matrices. The covariance need only be positive semidefinite. -/
theorem IsSolution.uniform_frobenius_sq_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      (∑ i, ∑ j, W t i j ^ 2) + ∑ i, ∑ j, M t i j ^ 2 ≤ C := by
  obtain ⟨b, hb, hcap⟩ := exists_covariance_cap hA
  have hAs : A.IsSymm := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  obtain ⟨C, hC, hu⟩ := h.uniform_gram_trace_bound_of_cap hτ hhalf hb hAs hcap
  refine ⟨C, hC, fun t ht => ?_⟩
  have hM : (M t)ᵀ = M t := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (h t ht).1.isHermitian.eq
  have hGram : Matrix.trace (M t * M t) = Matrix.trace (M t * (M t)ᵀ) := by rw [hM]
  have ht' := hu t ht
  rw [hGram] at ht'
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using ht'

end HebbianPCA
