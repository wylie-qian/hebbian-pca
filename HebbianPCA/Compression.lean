import HebbianPCA.Compactification
import HebbianPCA.Comparison
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Comparisons in a fixed frame for the kernel and range of the limiting scaled inverse. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

/-- The matrix representing the quadratic form `M` in the columns of a fixed frame. -/
def compress (E : Weight k r) (M : Weight k k) : Weight r r := Eᵀ * M * E

private theorem compress_symm {M : Weight k k} (hM : M.IsSymm) (E : Weight k r) :
    (compress E M).IsSymm := by
  simp only [Matrix.IsSymm, compress, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

theorem compress_posSemidef {M : Weight k k} (hM : M.PosSemidef) (E : Weight k r) :
    (compress E M).PosSemidef := by
  simpa only [compress, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same E

private theorem exists_pos_lower_for_pos_entries (v : Fin k → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < v i → a ≤ v i := by
  classical
  let indices := Finset.univ.filter fun i => 0 < v i
  by_cases h : indices.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image indices v h
    exact ⟨v i, (Finset.mem_filter.mp hi).2,
      fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  · refine ⟨1, zero_lt_one, fun i hi => False.elim (h ?_)⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private theorem real_spectral {M : Weight k k} (hM : M.IsHermitian) :
    let Q : Weight k k := hM.eigenvectorUnitary
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ M = Q * Matrix.diagonal hM.eigenvalues * Qᵀ := by
  simp only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact ⟨unitary.coe_star_mul_self hM.eigenvectorUnitary, unitary.coe_mul_star_self hM.eigenvectorUnitary,
    by simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.spectral_theorem⟩

/-- A positive definite real matrix dominates some positive scalar multiple of the identity. -/
theorem exists_posSemidef_sub_smul_one_of_posDef {A : Weight k k} (hA : A.PosDef) :
    ∃ a : ℝ, 0 < a ∧ (A - a • (1 : Weight k k)).PosSemidef := by
  let Q : Weight k k := hA.isHermitian.eigenvectorUnitary
  let v := hA.isHermitian.eigenvalues
  obtain ⟨_, hQQ, hSpectral⟩ := real_spectral hA.isHermitian
  obtain ⟨a, ha, hlower⟩ := exists_pos_lower_for_pos_entries v
  refine ⟨a, ha, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => v i - a)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hlower i (hA.eigenvalues_pos i))
  have hcap := hDiag.mul_mul_conjTranspose_same Q
  have hEq : Q * Matrix.diagonal (fun i => v i - a) * Qᴴ = A - a • (1 : Weight k k) := by
    change Q * Matrix.diagonal (fun i => v i - a) * Qᴴ = _
    rw [← Matrix.diagonal_sub v (fun _ => a), Matrix.conjTranspose_eq_transpose_of_trivial]
    have hDiag : Matrix.diagonal (fun _ : Fin k => a) = a • (1 : Weight k k) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hDiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hQQ, ← hSpectral]
  rwa [hEq] at hcap

/-- Every symmetric real matrix has a scalar lower bound. -/
theorem exists_posSemidef_add_smul_one_of_isSymm {M : Weight k k} (hM : M.IsSymm) :
    ∃ dneg : ℝ, 0 ≤ dneg ∧ (M + dneg • (1 : Weight k k)).PosSemidef := by
  have hH : M.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  let Q : Weight k k := hH.eigenvectorUnitary
  let v := hH.eigenvalues
  let dneg := ∑ i, |v i|
  obtain ⟨_, hQQ, hSpectral⟩ := real_spectral hH
  refine ⟨dneg, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => v i + dneg)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ v i + dneg
    have habs : |v i| ≤ dneg := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    linarith only [(neg_le_abs (v i)).trans habs]
  have hcap := hDiag.mul_mul_conjTranspose_same Q
  have hEq : Q * Matrix.diagonal (fun i => v i + dneg) * Qᴴ = M + dneg • (1 : Weight k k) := by
    have hDiag : Matrix.diagonal (fun _ : Fin k => dneg) = dneg • (1 : Weight k k) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [← Matrix.diagonal_add v (fun _ => dneg), Matrix.conjTranspose_eq_transpose_of_trivial,
      hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hQQ, ← hSpectral]
  rwa [hEq] at hcap

private theorem frame_projection_of_columns (Q : Weight k k) (P : Fin k → Prop)
    [DecidablePred P] (idx : Fin d ≃ {i // P i}) :
    let E : Weight k d := Matrix.of fun i j => Q i (idx j).1
    E * Eᵀ = Q * Matrix.diagonal (fun i => if P i then 1 else 0) * Qᵀ := by
  dsimp only
  ext i j
  have hsub : (∑ l : {l // P l}, Q i l.1 * Q j l.1) =
      ∑ l : Fin k, if P l then Q i l * Q j l else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin k))) (p := P)
        (fun l => Q i l * Q j l))
  calc
    _ = ∑ l : Fin d, Q i (idx l).1 * Q j (idx l).1 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    _ = ∑ l : {l // P l}, Q i l.1 * Q j l.1 :=
      idx.sum_comp (fun l : {l // P l} => Q i l.1 * Q j l.1)
    _ = ∑ l : Fin k, if P l then Q i l * Q j l else 0 := hsub
    _ = _ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : P l <;> simp [hl]

/-- The positive and zero eigenvectors of a real positive semidefinite matrix give complementary
orthonormal frames. The range projection has a positive lower comparison in that frame. -/
theorem exists_kernel_range_frames {K : Weight k k} (hK : K.PosSemidef) :
    ∃ (r d : ℕ) (U : Weight k d) (V : Weight k r) (κ : ℝ),
      0 < κ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧ U * Uᵀ + V * Vᵀ = 1 ∧
      K * V = 0 ∧ (K - κ • (U * Uᵀ)).PosSemidef := by
  classical
  let Q : Weight k k := hK.isHermitian.eigenvectorUnitary
  let e := hK.isHermitian.eigenvalues
  let P (i : Fin k) := 0 < e i
  let P₀ (i : Fin k) := ¬ P i
  let d := Fintype.card {i // P i}
  let r := Fintype.card {i // P₀ i}
  let u : Fin d ≃ {i // P i} := (Fintype.equivFin _).symm
  let v : Fin r ≃ {i // P₀ i} := (Fintype.equivFin _).symm
  let U : Weight k d := Matrix.of fun i j => Q i (u j).1
  let V : Weight k r := Matrix.of fun i j => Q i (v j).1
  let D : Weight k k := Matrix.diagonal fun i => if P i then 1 else 0
  let D₀ : Weight k k := Matrix.diagonal fun i => if P₀ i then 1 else 0
  obtain ⟨hQtQ, hQQt, hSpectral⟩ := real_spectral hK.isHermitian
  change K = Q * Matrix.diagonal e * Qᵀ at hSpectral
  obtain ⟨κ, hκ, hlower⟩ := exists_pos_lower_for_pos_entries e
  have hU : Uᵀ * U = 1 := by
    ext i j
    change (Qᵀ * Q) (u i).1 (u j).1 = (1 : Weight d d) i j
    rw [hQtQ, Matrix.one_apply, Matrix.one_apply]
    have heq : (u i).1 = (u j).1 ↔ i = j := ⟨fun h => u.injective (Subtype.ext h),
      fun h => congrArg (fun a => (u a).1) h⟩
    exact if_congr heq rfl rfl
  have hV : Vᵀ * V = 1 := by
    ext i j
    change (Qᵀ * Q) (v i).1 (v j).1 = (1 : Weight r r) i j
    rw [hQtQ, Matrix.one_apply, Matrix.one_apply]
    have heq : (v i).1 = (v j).1 ↔ i = j := ⟨fun h => v.injective (Subtype.ext h),
      fun h => congrArg (fun a => (v a).1) h⟩
    exact if_congr heq rfl rfl
  have hUV : Uᵀ * V = 0 := by
    ext i j
    change (Qᵀ * Q) (u i).1 (v j).1 = 0
    have hne : (u i).1 ≠ (v j).1 := fun h => (v j).2 (h ▸ (u i).2)
    rw [hQtQ, Matrix.one_apply, if_neg hne]
  have hUP : U * Uᵀ = Q * D * Qᵀ := frame_projection_of_columns Q P u
  have hVP : V * Vᵀ = Q * D₀ * Qᵀ := frame_projection_of_columns Q P₀ v
  have hProject : U * Uᵀ + V * Vᵀ = 1 := by
    have hSum : D + D₀ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hp : P i <;> simp [D, D₀, P₀, Matrix.diagonal_apply, Matrix.one_apply, hp]
      · simp [D, D₀, Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hUP, hVP, ← Matrix.add_mul, ← Matrix.mul_add, hSum, Matrix.mul_one, hQQt]
  have hKV : K * V = 0 := by
    ext i j
    have hEigen := congrFun (hK.isHermitian.mulVec_eigenvectorBasis (v j).1) i
    have hZero : e (v j).1 = 0 := le_antisymm (le_of_not_gt (v j).2) (hK.eigenvalues_nonneg _)
    change (K *ᵥ fun l => Q l (v j).1) i = 0
    simpa only [Q, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply, e, hZero, zero_smul]
      using hEigen
  refine ⟨r, d, U, V, κ, hκ, hU, hV, hUV, hProject, hKV, ?_⟩
  let diag := Matrix.diagonal fun i => e i - κ * (if P i then 1 else 0)
  have hDiag : diag.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ e i - κ * (if P i then 1 else 0)
    by_cases hp : P i
    · simpa only [if_pos hp, mul_one, sub_nonneg] using hlower i hp
    · simpa only [if_neg hp, mul_zero, sub_zero] using hK.eigenvalues_nonneg i
  have hLower := hDiag.mul_mul_conjTranspose_same Q
  have hDiagEq : diag = Matrix.diagonal e - κ • D := by
    dsimp only [diag, D]
    rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
    rfl
  simpa only [hDiagEq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← hUP, ← hSpectral] using hLower

private theorem dotProduct_self_nonneg (v : Fin r → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem dotProduct_cauchy_schwarz (v w : Fin r → ℝ) :
    dotProduct v w ^ 2 ≤ dotProduct v v * dotProduct w w := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private theorem dotProduct_sq_mulVec {S : Weight r r} (hS : S.IsSymm) (v : Fin r → ℝ) :
    dotProduct v ((S * S) *ᵥ v) = dotProduct (S *ᵥ v) (S *ᵥ v) := by
  have hvec : v ᵥ* S = S *ᵥ v := by simpa only [hS.eq] using Matrix.vecMul_transpose S v
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]

private theorem psd_cap_of_square_comparison {S : Weight r r} (hS : S.PosSemidef)
    {μ κ : ℝ} (hμ : 0 ≤ μ) (hκ : 0 < κ) (hcmp : (μ • S - κ • (S * S)).PosSemidef) :
    ((μ / κ) • (1 : Weight r r) - S).PosSemidef := by
  have hSymm : S.IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  constructor
  · change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hSymm.eq]
  · intro v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    let s := dotProduct v (S *ᵥ v)
    let p := dotProduct v v
    let z := dotProduct (S *ᵥ v) (S *ᵥ v)
    change s ≤ (μ / κ) * p
    have hsp : 0 ≤ s := by simpa only [s, star_trivial] using hS.2 v
    have hp : 0 ≤ p := dotProduct_self_nonneg v
    by_cases hzero : s = 0
    · rw [hzero]
      exact mul_nonneg (div_nonneg hμ hκ.le) hp
    have hspos : 0 < s := lt_of_le_of_ne hsp (Ne.symm hzero)
    have hz : κ * z ≤ μ * s := by
      simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_sq_mulVec hSymm, s, z] using hcmp.2 v
    have hprod : (κ * s) * s ≤ (μ * p) * s := by
      calc
        (κ * s) * s = κ * s ^ 2 := by ring
        _ ≤ κ * (p * z) := mul_le_mul_of_nonneg_left (dotProduct_cauchy_schwarz v (S *ᵥ v)) hκ.le
        _ = p * (κ * z) := by ring
        _ ≤ p * (μ * s) := mul_le_mul_of_nonneg_left hz hp
        _ = (μ * p) * s := by ring
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ).2
    exact mul_comm κ s ▸ (mul_le_mul_iff_of_pos_right hspos).1 hprod

/-- The lower comparison `μ M⁻¹ ≥ κ E Eᵀ` bounds the lateral matrix in the range frame
by `Eᵀ M E ≤ (μ / κ) I`. The estimate does not require a commuting block. -/
theorem compress_le_of_scaledInverse_lower {M : Weight k k} (hM : M.PosDef)
    {μ κ : ℝ} (hμ : 0 ≤ μ) (hκ : 0 < κ) (E : Weight k r)
    (hK : (μ • M⁻¹ - κ • (E * Eᵀ)).PosSemidef) :
    ((μ / κ) • (1 : Weight r r) - compress E M).PosSemidef := by
  have hMs : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hd := hM.det_pos.ne'.isUnit
  have hLeft : (M * E)ᵀ * M⁻¹ * (M * E) = compress E M := by
    rw [Matrix.transpose_mul, hMs, Matrix.mul_assoc Eᵀ M M⁻¹,
      Matrix.mul_nonsing_inv M hd, Matrix.mul_one, compress, Matrix.mul_assoc]
  have hRight : (M * E)ᵀ * (E * Eᵀ) * (M * E) = compress E M * compress E M := by
    simp only [compress, Matrix.transpose_mul, hMs, Matrix.mul_assoc]
  have hcmp := hK.conjTranspose_mul_mul_same (M * E)
  apply psd_cap_of_square_comparison (compress_posSemidef hM.posSemidef E) hμ hκ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hLeft, hRight] using hcmp

private theorem scaledInverse_exp_eq {τ : ℝ} (hτ : τ ≠ 0) (M : ℝ → Weight k k) (t : ℝ) :
    scaledInverse τ M (Real.exp (t / τ)) = Real.exp (-(t / τ)) • (M t)⁻¹ := by
  rw [scaledInverse, originalTime_exp hτ, Real.exp_neg]

/-- Once the limiting scaled inverse bounds `κ E Eᵀ`, the lateral block in `E` decays
at least as `exp (−t/τ) / κ` in semidefinite order. -/
theorem IsSolution.compress_range_le {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (E : Weight k r) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (hframe : (Klimit - κ • (E * Eᵀ)).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((Real.exp (-(t / τ)) / κ) • (1 : Weight r r) - compress E (M t)).PosSemidef := by
  have hu : 1 ≤ Real.exp (t / τ) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have hc := (hdom _ hu).add hframe
  rw [sub_add_sub_cancel, scaledInverse_exp_eq hτ.ne'] at hc
  exact compress_le_of_scaledInverse_lower (h t ht).1 (Real.exp_pos _).le hκ E hc

private theorem psd_quadratic_cauchy_schwarz {M : Weight k k} (hM : M.PosSemidef)
    (x y : Fin k → ℝ) :
    dotProduct x (M *ᵥ y) ^ 2 ≤ dotProduct x (M *ᵥ x) * dotProduct y (M *ᵥ y) := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hM
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [Matrix.dotProduct_mulVec] using dotProduct_cauchy_schwarz (B *ᵥ x) (B *ᵥ y)

private theorem cross_block_quadratic (E : Weight k r) (V : Weight k d) (M : Weight k k)
    (x : Fin d → ℝ) (y : Fin r → ℝ) :
    dotProduct x ((Vᵀ * M * E) *ᵥ y) = dotProduct (V *ᵥ x) (M *ᵥ (E *ᵥ y)) := by
  rw [Matrix.mul_assoc Vᵀ M E, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- In fixed frames, the square of a cross-block entry is at most the product of the two
lateral block caps. The frames can be rectangular. -/
theorem cross_block_entry_sq_le {M : Weight k k} (hM : M.PosSemidef)
    (E : Weight k r) (V : Weight k d) {α b : ℝ} (hb : 0 ≤ b)
    (hE : (α • (1 : Weight r r) - compress E M).PosSemidef)
    (hV : (b • (1 : Weight d d) - compress V M).PosSemidef) (i : Fin d) (j : Fin r) :
    ((Vᵀ * M * E) i j) ^ 2 ≤ b * α := by
  let x : Fin d → ℝ := Pi.single i 1
  let y : Fin r → ℝ := Pi.single j 1
  have hEntry : (Vᵀ * M * E) i j = dotProduct x ((Vᵀ * M * E) *ᵥ y) := by
    simp only [x, y, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply]
  have hxCap : dotProduct (V *ᵥ x) (M *ᵥ (V *ᵥ x)) ≤ b := by
    rw [← cross_block_quadratic]
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul, compress, x,
      single_one_dotProduct, Pi.single_eq_same, mul_one] using hV.2 x
  have hyCap : dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) ≤ α := by
    rw [← cross_block_quadratic]
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul, compress, y,
      single_one_dotProduct, Pi.single_eq_same, mul_one] using hE.2 y
  have hy : 0 ≤ dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) := by
    simpa only [star_trivial] using hM.2 (E *ᵥ y)
  rw [hEntry, cross_block_quadratic]
  exact (psd_quadratic_cauchy_schwarz hM (V *ᵥ x) (E *ᵥ y)).trans
    (mul_le_mul hxCap hyCap hy hb)

/-- The cross block of the lateral matrix has entrywise square decay at the rate of the
degenerate block when the other block has a fixed cap. -/
theorem IsSolution.cross_block_entry_sq_le {τ κ b : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hb : 0 ≤ b)
    {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (E : Weight k r) (V : Weight k d) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (hframe : (Klimit - κ • (E * Eᵀ)).PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hcap : (b • (1 : Weight d d) - compress V (M t)).PosSemidef) (i : Fin d) (j : Fin r) :
    ((Vᵀ * M t * E) i j) ^ 2 ≤ b * (Real.exp (-(t / τ)) / κ) :=
  HebbianPCA.cross_block_entry_sq_le (h t ht).1.posSemidef E V hb
    (h.compress_range_le hτ hκ E hdom hframe ht) hcap i j

private theorem psd_smul {P : Weight r r} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef := by
  have hs : P.IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hs.smul c).eq
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hP.2 v)

/-- A Gram matrix is bounded above by its trace times identity. -/
theorem gram_le_frobenius_sq (X : Weight k r) :
    (((∑ i, ∑ j, (X i j) ^ 2) : ℝ) • (1 : Weight r r) - Xᵀ * X).PosSemidef := by
  have hGram : (Xᵀ * X).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self X
  constructor
  · have hS : (Xᵀ * X).IsSymm := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGram.eq
    change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hS.eq]
  · intro v
    have hquad : dotProduct v ((Xᵀ * X) *ᵥ v) = dotProduct (X *ᵥ v) (X *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hquad]
    calc
      dotProduct (X *ᵥ v) (X *ᵥ v) = ∑ i, (dotProduct (X i) v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, pow_two]
      _ ≤ ∑ i, dotProduct (X i) (X i) * dotProduct v v :=
        Finset.sum_le_sum fun i _ => dotProduct_cauchy_schwarz (X i) v
      _ = (∑ i, ∑ j, X i j ^ 2) * dotProduct v v := by
        simp only [Finset.sum_mul, pow_two, dotProduct]

/-- The defect comparison in a fixed orthonormal frame. The correction is the Gram matrix
of the scaled inverse applied to that frame, so it vanishes in a limiting kernel frame. -/
theorem IsSolution.compressed_lateral_rhs_lower {τ a dneg : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (ha : 0 ≤ a) {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (hD₀ : (defect τ (W 0) (M 0) + dneg • 1).PosSemidef)
    (V : Weight k r) (hV : Vᵀ * V = 1) {t : ℝ} (ht : 0 ≤ t) :
    let K := scaledInverse τ M (Real.exp (t / τ))
    (τ • compress V (rhsM τ A (W t) (M t)) + compress V (M t) -
      (2 * τ * a) • (1 : Weight r r) + (a * dneg) • ((K * V)ᵀ * (K * V))).PosSemidef := by
  let K := scaledInverse τ M (Real.exp (t / τ))
  let D₀ := defect τ (W 0) (M 0)
  let c := 2 * τ * a
  have hspan : 1 ≤ Real.exp (t / τ) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have hKsymm : K.IsSymm := h.scaledInverse_isSymm hτ.le hspan
  have hKherm : Kᴴ = K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hKsymm.eq
  have hscaled : (M t)⁻¹ * (Real.exp (-(2 / τ * t)) • D₀) * (M t)⁻¹ = K * D₀ * K := by
    have hexp : Real.exp (-(2 / τ * t)) = Real.exp (-(t / τ)) * Real.exp (-(t / τ)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hτ.ne']
      ring
    simp only [K, scaledInverse_exp_eq hτ.ne', Matrix.mul_smul, Matrix.smul_mul, smul_smul, hexp]
  have hL := h.lateral_rhs_lower_bound hτ hhalf ha hA haA ht
  change (_ - a • ((M t)⁻¹ * (Real.exp (-(2 / τ * t)) • D₀) * (M t)⁻¹)).PosSemidef at hL
  rw [hscaled] at hL
  have hPos := psd_smul (hD₀.conjTranspose_mul_mul_same K) ha
  change (a • (Kᴴ * (D₀ + dneg • 1) * K)).PosSemidef at hPos
  rw [hKherm] at hPos
  have hFull := hL.add hPos
  have hExpand : τ • rhsM τ A (W t) (M t) + M t - c • 1 - a • (K * D₀ * K) +
        a • (K * (D₀ + dneg • 1) * K) =
      τ • rhsM τ A (W t) (M t) + M t - c • 1 + (a * dneg) • (K * K) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_smul]
    module
  change (_ + a • (K * (D₀ + dneg • 1) * K)).PosSemidef at hFull
  rw [hExpand] at hFull
  have hCompressed := compress_posSemidef hFull V
  have hGram : Vᵀ * (K * K) * V = (K * V)ᵀ * (K * V) := by
    simp only [Matrix.transpose_mul, hKsymm.eq, Matrix.mul_assoc]
  simpa only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, hGram, c] using hCompressed

private theorem hasDerivWithinAt_compress {P : ℝ → Weight k k} {Z : Weight k k} (V : Weight k r)
    {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun x => P x i j) (Z i j) s t) (i j : Fin r) :
    HasDerivWithinAt (fun x => compress V (P x) i j) (compress V Z i j) s t := by
  have hVt (a : Fin r) (b : Fin k) :
      HasDerivWithinAt (fun _ : ℝ => Vᵀ a b) ((0 : Weight r k) a b) s t :=
    hasDerivWithinAt_const t s _
  have hV (a : Fin k) (b : Fin r) :
      HasDerivWithinAt (fun _ : ℝ => V a b) ((0 : Weight k r) a b) s t :=
    hasDerivWithinAt_const t s _
  have hd (a : Fin r) (b : Fin k) :
      HasDerivWithinAt (fun x => (Vᵀ * P x) a b) ((Vᵀ * Z) a b) s t := by
    simpa only [Matrix.zero_mul, zero_add] using hasDerivWithinAt_matrix_mul_apply hVt h a b
  simpa only [compress, Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply hd hV i j

private theorem hasDerivWithinAt_quadratic {P : ℝ → Weight r r} {Z : Weight r r}
    {s : Set ℝ} {t : ℝ} (v : Fin r → ℝ)
    (h : ∀ i j, HasDerivWithinAt (fun x => P x i j) (Z i j) s t) :
    HasDerivWithinAt (fun x => dotProduct v (P x *ᵥ v)) (dotProduct v (Z *ᵥ v)) s t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ => (h i j).mul_const (v j)).const_mul (v i)

private theorem lateral_barrier {τ b s t : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (hst : s ≤ t)
    {P dP : ℝ → Weight r r} (hstart : (P s).PosSemidef) (hP : (P t).IsSymm)
    (hderiv : ∀ x, 0 ≤ x → ∀ i j, HasDerivWithinAt (fun y => P y i j) (dP x i j) (Ici 0) x)
    (hforce : ∀ x, s ≤ x → (τ • dP x + P x - b • (1 : Weight r r)).PosSemidef) :
    (P t - (b * (1 - Real.exp (-(τ⁻¹ * (t - s))))) • (1 : Weight r r)).PosSemidef := by
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP.sub (Matrix.isSymm_one.smul (b * (1 - Real.exp (-(τ⁻¹ * (t - s))))))).eq
  · intro v
    let Q (x : ℝ) := dotProduct v (P x *ᵥ v)
    let R (x : ℝ) := dotProduct v (dP x *ᵥ v)
    let p := dotProduct v v
    let f (x : ℝ) := Real.exp (τ⁻¹ * (x - s)) * (Q x - b * p)
    let df (x : ℝ) := Real.exp (τ⁻¹ * (x - s)) * τ⁻¹ * (τ * R x + Q x - b * p)
    have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt f (df x) (Ici 0) x := by
      have he : HasDerivAt (fun y : ℝ => Real.exp (τ⁻¹ * (y - s)))
          (Real.exp (τ⁻¹ * (x - s)) * τ⁻¹) x := by
        simpa only [mul_one] using (((hasDerivAt_id' x).sub_const s).const_mul τ⁻¹).exp
      have hq := (hasDerivWithinAt_quadratic v (hderiv x hx)).sub_const (b * p)
      convert he.hasDerivWithinAt.mul hq using 1
      change _ = _ + _ * R x
      dsimp only [df]
      field_simp [hτ.ne']
      ring
    have hpos (x : ℝ) (hx : s ≤ x) : 0 ≤ df x := by
      have hr : 0 ≤ τ * R x + Q x - b * p := by
        simpa only [Q, R, p, star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec_assoc, dotProduct_sub, dotProduct_add, dotProduct_smul,
          Matrix.one_mulVec, smul_eq_mul] using (hforce x hx).2 v
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hτ.le)) hr
    have hmono : MonotoneOn f (Ici s) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (fun x hx => (hd x (hs.trans hx)).continuousWithinAt.mono (Ici_subset_Ici.mpr hs))
        (fun x hx => (hd x (hs.trans (interior_subset hx))).mono
          (interior_subset.trans (Ici_subset_Ici.mpr hs)))
        (fun x hx => hpos x (interior_subset hx))
    have hq0 : 0 ≤ Q s := by simpa only [Q, star_trivial] using hstart.2 v
    have hbase : -(b * p) ≤ f s := by
      simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith only [hq0]
    have hl := hbase.trans (hmono (left_mem_Ici : s ∈ Ici s) (mem_Ici.mpr hst) hst)
    have hscaled := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-(τ⁻¹ * (t - s)))).le
    dsimp only [f] at hscaled
    rw [← mul_assoc (Real.exp _) (Real.exp _) _, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hscaled
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    change _ * p ≤ Q t
    nlinarith only [hscaled]

/-- The lateral matrix eventually has every strict lower barrier below `2τa` on a fixed
orthonormal frame in the kernel of the limiting scaled inverse. -/
theorem IsSolution.eventually_compress_kernel_lower {τ a dneg c : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (ha : 0 ≤ a) (hdneg : 0 ≤ dneg) (hc : c < 2 * τ * a)
    {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (hD₀ : (defect τ (W 0) (M 0) + dneg • 1).PosSemidef)
    {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (V : Weight k r) (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) :
    ∀ᶠ t in atTop, (compress V (M t) - c • (1 : Weight r r)).PosSemidef := by
  let b := (c + 2 * τ * a) / 2
  let P := fun t => compress V (M t)
  let dP := fun t => compress V (rhsM τ A (W t) (M t))
  let X := fun t : ℝ => scaledInverse τ M (Real.exp (t / τ)) * V
  let m := fun t : ℝ => ∑ i, ∑ j, (X t i j) ^ 2
  have hcb : c < b := by dsimp [b]; linarith only [hc]
  have hb : b < 2 * τ * a := by dsimp [b]; linarith only [hc]
  have htime : Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)
  have hX : Tendsto X atTop (𝓝 (0 : Weight k r)) := by
    have hmul : Continuous (fun K : Weight k k => K * V) := continuous_id.matrix_mul continuous_const
    simpa only [X, Function.comp_def, hKV] using (hmul.tendsto Klimit).comp (hK.comp htime)
  have hm : Tendsto m atTop (𝓝 0) := by
    have hcont : Continuous (fun Z : Weight k r => ∑ i, ∑ j, (Z i j) ^ 2) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_apply_apply i j).pow 2
    simpa [m, Function.comp_def] using (hcont.tendsto (0 : Weight k r)).comp hX
  have heps : ∀ᶠ t in atTop, (a * dneg) * m t < 2 * τ * a - b := by
    have hz : Tendsto (fun t => (a * dneg) * m t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hm.const_mul (a * dneg)
    exact (tendsto_order.1 hz).2 _ (sub_pos.mpr hb)
  obtain ⟨s, hs, hsmall⟩ : ∃ s : ℝ, 0 ≤ s ∧ ∀ t, s ≤ t →
      (a * dneg) * m t < 2 * τ * a - b := by
    obtain ⟨s, hs⟩ := eventually_atTop.mp heps
    exact ⟨max s 0, le_max_right _ _, fun t ht => hs t ((le_max_left _ _).trans ht)⟩
  have hforce (t : ℝ) (ht : s ≤ t) :
      (τ • dP t + P t - b • (1 : Weight r r)).PosSemidef := by
    have hLower := h.compressed_lateral_rhs_lower hτ hhalf ha hA haA hD₀ V hV (hs.trans ht)
    change (τ • dP t + P t - (2 * τ * a) • (1 : Weight r r) +
      (a * dneg) • ((X t)ᵀ * X t)).PosSemidef at hLower
    have hmCap := psd_smul (gram_le_frobenius_sq (X t)) (mul_nonneg ha hdneg)
    change ((a * dneg) • (m t • (1 : Weight r r) - (X t)ᵀ * X t)).PosSemidef at hmCap
    have hcCap : 0 ≤ 2 * τ * a - b - (a * dneg) * m t :=
      sub_nonneg.mpr (hsmall t ht).le
    have hpsd := (hLower.add hmCap).add (psd_smul Matrix.PosSemidef.one hcCap)
    have heq :
        τ • dP t + P t - (2 * τ * a) • (1 : Weight r r) + (a * dneg) • ((X t)ᵀ * X t) +
          (a * dneg) • (m t • 1 - (X t)ᵀ * X t) +
          (2 * τ * a - b - (a * dneg) * m t) • 1 = τ • dP t + P t - b • 1 := by
      module
    rwa [heq] at hpsd
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(τ⁻¹ * (t - s)))) atTop (𝓝 0) := by
    have hsTime : Tendsto (fun t : ℝ => t - s) atTop atTop := by
      refine tendsto_atTop.2 (fun c' => ?_)
      filter_upwards [eventually_ge_atTop (c' + s)] with x hx
      linarith only [hx]
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp
      (hsTime.const_mul_atTop_of_neg (neg_neg_of_pos (inv_pos.mpr hτ)))
  have hApproach : Tendsto (fun t : ℝ => b * (1 - Real.exp (-(τ⁻¹ * (t - s))))) atTop (𝓝 b) := by
    simpa only [sub_zero, mul_one] using (hExp.const_sub (1 : ℝ)).const_mul b
  filter_upwards [eventually_ge_atTop s, (tendsto_order.1 hApproach).1 c hcb] with t ht hc'
  have hMpos (x : ℝ) (hx : 0 ≤ x) := (h x hx).1
  have hMsym : (M t).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hMpos t (hs.trans ht)).isHermitian.eq
  have hCompar := lateral_barrier (P := P) (dP := dP) hτ hs ht
    (compress_posSemidef (hMpos s hs).posSemidef V) (compress_symm hMsym V)
    (fun x hx => hasDerivWithinAt_compress V (h x hx).2.2) hforce
  let z := b * (1 - Real.exp (-(τ⁻¹ * (t - s))))
  have hRest : 0 ≤ z - c := by exact sub_nonneg.mpr hc'.le
  have hsummed := hCompar.add (psd_smul (r := r) Matrix.PosSemidef.one hRest)
  have heq : P t - z • (1 : Weight r r) + (z - c) • 1 = P t - c • 1 := by module
  rwa [heq] at hsummed

end HebbianPCA
