import HebbianPCA.CompressedError
import HebbianPCA.Dissipation
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Energy identities and projection estimates for the square-root gradient inequality. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- The defect between the square of the average and the average of the squares is exact.
No commutation of the two matrices is needed. -/
theorem square_weighted_mean_defect (q : ℝ) (N S : Weight k k) :
    q • (N * N) + (1 - q) • (S * S) - (q • N + (1 - q) • S) * (q • N + (1 - q) • S) =
      (q * (1 - q)) • ((N - S) * (N - S)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_sub]
  module

/-- For the polar factor of a full row rank matrix, the rectangular Gram relation gives
orthonormal rows and the stated cross product. -/
theorem polar_rectangular_gram {R : Weight k k} (hR : R.PosDef) (Y : Weight k n)
    (hSquare : Y * Yᵀ = R * R) :
    let Q := R⁻¹ * Y
    Q * Qᵀ = 1 ∧ Y * Qᵀ = R := by
  have hSym : R⁻¹ᵀ = R⁻¹ := by simpa using hR.inv.isHermitian.eq
  have hd := hR.det_pos.ne'.isUnit
  constructor
  · simp only [Matrix.transpose_mul, hSym]
    rw [Matrix.mul_assoc R⁻¹ Y (Yᵀ * R⁻¹), ← Matrix.mul_assoc Y Yᵀ R⁻¹, hSquare,
      Matrix.mul_nonsing_inv_cancel_right R R hd, Matrix.nonsing_inv_mul R hd]
  · rw [Matrix.transpose_mul, hSym, ← Matrix.mul_assoc Y Yᵀ R⁻¹, hSquare,
      Matrix.mul_nonsing_inv_cancel_right R R hd]

/-- The endpoint potential is a squared weighted gradient minus half a projection trace. -/
theorem endpoint_potential_square {A : Weight n n} (hA : A.PosDef) (Y Q : Weight k n) {R : Weight k k}
    (hYQ : Y * Qᵀ = R) :
    (1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R =
      (1 / 2 : ℝ) * Matrix.trace ((Y * A⁻¹ - Q) * A * (Y * A⁻¹ - Q)ᵀ) -
        (1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q)) := by
  let L := Y * A⁻¹
  have hInv : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hLA : L * A = Y := Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit
  have hALt : A * Lᵀ = Yᵀ := by
    simpa only [Matrix.transpose_mul, hAs] using congrArg Matrix.transpose hLA
  have hQQ : Matrix.trace (Q * A * Qᵀ) = Matrix.trace (A * (Qᵀ * Q)) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (Qᵀ * Q) A]
  have hQY : Matrix.trace (Q * Yᵀ) = Matrix.trace R := by
    rw [← Matrix.trace_transpose (Q * Yᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, hYQ]
  have hLL : Matrix.trace (L * A * Lᵀ) = Matrix.trace (Y * A⁻¹ * Yᵀ) := by
    rw [hLA, show Lᵀ = A⁻¹ * Yᵀ by simp only [L, Matrix.transpose_mul, hInv], Matrix.mul_assoc]
  have hLQ : Matrix.trace (L * A * Qᵀ) = Matrix.trace R := by rw [hLA, hYQ]
  have hQL : Matrix.trace (Q * A * Lᵀ) = Matrix.trace R := by rw [Matrix.mul_assoc, hALt, hQY]
  change _ = (1 / 2 : ℝ) * Matrix.trace ((L - Q) * A * (L - Q)ᵀ) - _
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    hLL, hLQ, hQL, hQQ]
  ring

private theorem trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i, (hM.eigenvalues i) ^ p := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let D := Matrix.diagonal hM.eigenvalues
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUt : U * star U = 1 := unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hSpec : M = U * D * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, D] using hM.spectral_theorem
  have hc : SemiconjBy U D M := by
    change U * D = M * U
    rw [hSpec, Matrix.mul_assoc (U * D) (star U) U, hU, Matrix.mul_one]
  have hp : M ^ p = U * D ^ p * star U := by
    have hp := congrArg (fun X : Matrix ι ι ℝ => X * star U) (hc.pow_right p).eq
    change U * D ^ p * star U = M ^ p * U * star U at hp
    rw [Matrix.mul_assoc (M ^ p) U (star U), hUt, Matrix.mul_one] at hp
    exact hp.symm
  rw [hp, Matrix.trace_mul_cycle U (D ^ p) (star U), hU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]

private theorem eigenvalues_le_one_of_complement_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hComp : (1 - M).PosSemidef) (i : ι) :
    hM.eigenvalues i ≤ 1 := by
  let v : ι → ℝ := hM.eigenvectorBasis i
  have hv : v ≠ 0 := hM.eigenvectorBasis.orthonormal.ne_zero i
  have he : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
  have hf := hComp.2 v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hf
  have hp : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).2 v hv
  have hprod : 0 ≤ (1 - hM.eigenvalues i) * dotProduct (star v) v := by
    simpa only [sub_mul, one_mul] using hf
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hp)

private theorem round_unit_interval {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |x - ((if (1 / 2 : ℝ) ≤ x then (1 : ℕ) else 0) : ℝ)| ≤ 2 * (x - x ^ 2) := by
  by_cases hh : (1 / 2 : ℝ) ≤ x
  · simp only [if_pos hh, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2 * x - 1 by linarith only [hh])]
  · simp only [if_neg hh, Nat.cast_zero, sub_zero, abs_of_nonneg hx]
    have hh' : x ≤ 1 / 2 := (lt_of_not_ge hh).le
    nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith only [hh'])]

/-- A symmetric contraction with nonnegative spectrum has trace close to a natural number.
The error is bounded by twice its trace defect from being idempotent. -/
theorem exists_nat_trace_rounding {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hComp : (1 - M).PosSemidef) :
    ∃ m : ℕ, |Matrix.trace M - (m : ℝ)| ≤ 2 * Matrix.trace (M - M * M) := by
  let e := hM.isHermitian.eigenvalues
  let digit (i : ι) : ℕ := if (1 / 2 : ℝ) ≤ e i then 1 else 0
  have ht : Matrix.trace M = ∑ i, e i := by
    simpa only [pow_one, e] using trace_pow_eq_sum_eigenvalues hM.isHermitian 1
  have ht₂ : Matrix.trace (M * M) = ∑ i, (e i) ^ 2 := by
    simpa only [pow_two, e] using trace_pow_eq_sum_eigenvalues hM.isHermitian 2
  refine ⟨∑ i, digit i, ?_⟩
  rw [Matrix.trace_sub, ht, ht₂, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |e i - (digit i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * (e i - e i ^ 2) := Finset.sum_le_sum fun i _ => by
      simpa only [e, digit, Nat.cast_ite, Nat.cast_zero] using
        round_unit_interval (hM.eigenvalues_nonneg i) (eigenvalues_le_one_of_complement_psd hM.1 hComp i)
    _ = _ := by rw [Finset.mul_sum]

private theorem nat_eq_of_abs_cast_sub_lt_one {m p : ℕ} (h : |(m : ℝ) - (p : ℝ)| < 1) : m = p := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hm | hp
  · have hs : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    linarith only [hs, (abs_lt.mp h).1]
  · have hs : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
    linarith only [hs, (abs_lt.mp h).2]

/-- Near a projection, the integer selected by trace rounding is the projection's trace.
The two strict bounds follow by continuity in applications. -/
theorem abs_trace_gap_le_trace_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hM : M.PosSemidef) (hMcomp : (1 - M).PosSemidef)
    (hP : P.PosSemidef) (hPcomp : (1 - P).PosSemidef) (hIdem : P * P = P)
    (hClose : |Matrix.trace M - Matrix.trace P| < 1 / 4)
    (hDefect : 2 * Matrix.trace (M - M * M) < 1 / 4) :
    |Matrix.trace M - Matrix.trace P| ≤ 2 * Matrix.trace (M - M * M) := by
  obtain ⟨m, hm⟩ := exists_nat_trace_rounding hM hMcomp
  obtain ⟨p, hp⟩ := exists_nat_trace_rounding hP hPcomp
  rw [hIdem, sub_self, Matrix.trace_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hp
  have hnear : |(m : ℝ) - (p : ℝ)| < 1 := by
    rw [← hp]
    calc
      |(m : ℝ) - Matrix.trace P| ≤ |(m : ℝ) - Matrix.trace M| + |Matrix.trace M - Matrix.trace P| :=
        abs_sub_le _ _ _
      _ < 1 := by rw [abs_sub_comm (m : ℝ) (Matrix.trace M)]; linarith only [hm, hClose, hDefect]
  simpa only [nat_eq_of_abs_cast_sub_lt_one hnear, hp] using hm

private theorem posSemidef_of_symmetric_idempotent {P : Weight n n} (hSym : P.IsSymm)
    (hIdem : P * P = P) : P.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSym.eq, hIdem] using
    Matrix.posSemidef_conjTranspose_mul_self P

private theorem projection_complement_posSemidef {P : Weight n n} (hSym : P.IsSymm)
    (hIdem : P * P = P) : (1 - P).PosSemidef := by
  apply posSemidef_of_symmetric_idempotent (Matrix.isSymm_one.sub hSym)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hIdem]
  abel

private theorem sum_subtype_univ_eq_sum_filter {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    (∑ i : {i // p i}, f i.1) = ∑ i ∈ Finset.univ.filter p, f i := by
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ι)) (p := p) f)

private theorem sum_over_eigenvalue_blocks (e : Fin n → ℝ) (f : ℝ → Fin n → ℝ) :
    (∑ t ∈ Finset.univ.image e, ∑ i : {i // e i = t}, f t i.1) = ∑ i, f (e i) i := by
  classical
  calc
    _ = ∑ t ∈ Finset.univ.image e, ∑ i ∈ Finset.univ.filter (fun i => e i = t), f t i :=
      Finset.sum_congr rfl fun t _ => sum_subtype_univ_eq_sum_filter _ _
    _ = ∑ t ∈ Finset.univ.image e, ∑ i ∈ Finset.univ.filter (fun i => e i = t), f (e i) i := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_congr rfl fun i hi => congrArg (fun z => f z i) (Finset.mem_filter.1 hi).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem e hi) fun i => f (e i) i

private theorem submatrix_projection_of_offBlock_zero {P : Weight n n} (hIdem : P * P = P)
    (p : Fin n → Prop) [DecidablePred p] (hCross : ∀ i j, p i → ¬ p j → P i j = 0) :
    let B := P.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1)
    B * B = B := by
  dsimp only
  ext i j
  change (∑ a : {i // p i}, P i.1 a.1 * P a.1 j.1) = P i.1 j.1
  have hfull := congrArg (fun M : Weight n n => M i.1 j.1) hIdem
  change (∑ a, P i.1 a * P a j.1) = P i.1 j.1 at hfull
  have hsplit := Fintype.sum_subtype_add_sum_subtype p (fun a => P i.1 a * P a j.1)
  have hOut : (∑ a : {i // ¬ p i}, P i.1 a.1 * P a.1 j.1) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hCross _ _ i.2 a.2, zero_mul]
  rw [hOut, add_zero, hfull] at hsplit
  exact hsplit

/-- The trace defect of a block cut from an orthogonal projector is the sum of squares of
the entries going from that block to its complement. -/
theorem trace_submatrix_projection_defect {P : Weight n n} (hSym : P.IsSymm) (hIdem : P * P = P)
    (p : Fin n → Prop) [DecidablePred p] :
    let B := P.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1)
    Matrix.trace (B - B * B) = ∑ i : {i // p i}, ∑ j : {j // ¬ p j}, P i.1 j.1 ^ 2 := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hs (j : Fin n) : P j i.1 = P i.1 j := congrArg (fun M : Weight n n => M i.1 j) hSym.eq
  have hfull := congrArg (fun M : Weight n n => M i.1 i.1) hIdem
  change (∑ a, P i.1 a * P a i.1) = P i.1 i.1 at hfull
  have hsplit := Fintype.sum_subtype_add_sum_subtype p (fun a => P i.1 a * P a i.1)
  rw [hfull] at hsplit
  have hsplit' : (∑ j : {j // p j}, P i.1 j.1 * P j.1 i.1) +
      (∑ j : {j // ¬ p j}, P i.1 j.1 ^ 2) = P i.1 i.1 := by
    simpa only [hs, pow_two] using hsplit
  linarith only [hsplit']

private def eigBlock (e : Fin n → ℝ) (z : ℝ) (P : Weight n n) :
    Matrix {i : Fin n // e i = z} {i : Fin n // e i = z} ℝ :=
  P.submatrix Subtype.val Subtype.val

private theorem eigBlock_projector_psd {P : Weight n n} (hSym : P.IsSymm) (hIdem : P * P = P)
    (e : Fin n → ℝ) (z : ℝ) :
    (eigBlock e z P).PosSemidef ∧ (1 - eigBlock e z P).PosSemidef := by
  classical
  refine ⟨(posSemidef_of_symmetric_idempotent hSym hIdem).submatrix Subtype.val, ?_⟩
  let f (i : {i // e i = z}) : Fin n := i.1
  have h := (projection_complement_posSemidef hSym hIdem).submatrix f
  change (((1 : Weight n n).submatrix f f) - P.submatrix f f).PosSemidef at h
  rw [Matrix.submatrix_one f Subtype.val_injective] at h
  exact h

private theorem eigBlock_projector_of_commutes {P : Weight n n} (hIdem : P * P = P)
    (e : Fin n → ℝ) (hcomm : Matrix.diagonal e * P = P * Matrix.diagonal e) (z : ℝ) :
    eigBlock e z P * eigBlock e z P = eigBlock e z P := by
  classical
  apply submatrix_projection_of_offBlock_zero hIdem (fun i => e i = z)
  intro i j hi hj
  have h := congrArg (fun M : Weight n n => M i j) hcomm
  change (Matrix.diagonal e * P) i j = (P * Matrix.diagonal e) i j at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hne : e i - e j ≠ 0 := sub_ne_zero.mpr fun h' => hj (h'.symm.trans hi)
  have hz : (e i - e j) * P i j = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hz).resolve_left hne

private theorem trace_diagonal_mul_eq_sum_blocks (e : Fin n → ℝ) (P : Weight n n) :
    Matrix.trace (Matrix.diagonal e * P) =
      ∑ z ∈ Finset.univ.image e, z * Matrix.trace (eigBlock e z P) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, eigBlock, Matrix.submatrix_apply]
  simp_rw [Finset.mul_sum]
  exact (sum_over_eigenvalue_blocks e (fun z i => z * P i i)).symm

private theorem trace_block_defects_eq_offBlock (e : Fin n → ℝ) {P : Weight n n}
    (hSym : P.IsSymm) (hIdem : P * P = P) :
    (∑ z ∈ Finset.univ.image e, Matrix.trace (eigBlock e z P - eigBlock e z P * eigBlock e z P)) =
      ∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2 := by
  classical
  calc
    _ = ∑ z ∈ Finset.univ.image e, ∑ i : {i // e i = z}, ∑ j : {j // ¬ e j = z}, P i.1 j.1 ^ 2 :=
      Finset.sum_congr rfl fun z _ => trace_submatrix_projection_defect hSym hIdem (fun i => e i = z)
    _ = ∑ z ∈ Finset.univ.image e, ∑ i : {i // e i = z}, ∑ j : Fin n,
        if z = e j then 0 else P i.1 j ^ 2 := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_subtype_univ_eq_sum_filter (fun j : Fin n => ¬ e j = z) (fun j => P i.1 j ^ 2),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : e j = z
      · rw [if_neg (fun hne : ¬ e j = z => hne hz), if_pos hz.symm]
      · rw [if_pos hz, if_neg (Ne.symm hz)]
    _ = _ := sum_over_eigenvalue_blocks e (fun z i => ∑ j, if z = e j then 0 else P i j ^ 2)

private theorem offBlock_sq_le_commutator_sq (e : Fin n → ℝ) (P : Weight n n) {γ : ℝ}
    (hγ : 0 < γ) (hgap : ∀ i j, e i ≠ e j → γ ≤ |e i - e j|) :
    γ ^ 2 * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2) ≤
      ∑ i, ∑ j, ((Matrix.diagonal e * P - P * Matrix.diagonal e) i j) ^ 2 := by
  classical
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (P i j) (e j),
    ← sub_mul, mul_pow]
  by_cases hij : e i = e j
  · rw [if_pos hij, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [if_neg hij]
    have hsq : γ ^ 2 ≤ (e i - e j) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hγ.le (hgap i j hij) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- In diagonal spectral coordinates, the change of the trace objective near a commuting
orthogonal projector is bounded by the square of the commutator. Equal eigenvalues may repeat. -/
theorem eventually_trace_diag_gap_le_commutator (e : Fin n → ℝ) {b γ : ℝ}
    (hb : 0 ≤ b) (hcap : ∀ i, |e i| ≤ b) (hγ : 0 < γ)
    (hgap : ∀ i j, e i ≠ e j → γ ≤ |e i - e j|)
    {P₀ : Weight n n} (hP₀s : P₀.IsSymm) (hP₀i : P₀ * P₀ = P₀)
    (hP₀c : Matrix.diagonal e * P₀ = P₀ * Matrix.diagonal e) :
    ∀ᶠ P in 𝓝 P₀, P.IsSymm → P * P = P →
      |Matrix.trace (Matrix.diagonal e * P) - Matrix.trace (Matrix.diagonal e * P₀)| ≤
        (2 * b / γ ^ 2) * ∑ i, ∑ j, ((Matrix.diagonal e * P - P * Matrix.diagonal e) i j) ^ 2 := by
  classical
  let values := Finset.univ.image e
  let B := eigBlock e
  have hClose : ∀ᶠ P in 𝓝 P₀, ∀ z ∈ values,
      |Matrix.trace (B z P) - Matrix.trace (B z P₀)| < 1 / 4 ∧
      2 * Matrix.trace (B z P - B z P * B z P) < 1 / 4 := by
    refine (Finset.eventually_all values).2 fun z _ => ?_
    have hBlock : Continuous (B z) := continuous_id.matrix_submatrix Subtype.val Subtype.val
    have hBlockTr := hBlock.matrix_trace
    have hTraceLim : Tendsto (fun P => |Matrix.trace (B z P) - Matrix.trace (B z P₀)|) (𝓝 P₀) (𝓝 0) := by
      have h := (hBlockTr.tendsto P₀).sub_const (Matrix.trace (B z P₀))
      simpa only [sub_self, abs_zero] using h.abs
    have hDef : Continuous (fun P => 2 * Matrix.trace (B z P - B z P * B z P)) :=
      continuous_const.mul ((hBlock.sub (hBlock.mul hBlock)).matrix_trace)
    have hDefLim : Tendsto (fun P => 2 * Matrix.trace (B z P - B z P * B z P)) (𝓝 P₀) (𝓝 0) := by
      simpa only [B, eigBlock_projector_of_commutes hP₀i e hP₀c z, sub_self, Matrix.trace_zero, mul_zero]
        using hDef.tendsto P₀
    exact ((tendsto_order.1 hTraceLim).2 (1 / 4) (by norm_num)).and
      ((tendsto_order.1 hDefLim).2 (1 / 4) (by norm_num))
  filter_upwards [hClose] with P hnear hPs hPi
  have hGap (z : ℝ) (hz : z ∈ values) :
      |Matrix.trace (B z P) - Matrix.trace (B z P₀)| ≤ 2 * Matrix.trace (B z P - B z P * B z P) := by
    obtain ⟨hM, hMc⟩ := eigBlock_projector_psd hPs hPi e z
    obtain ⟨hPb, hPbc⟩ := eigBlock_projector_psd hP₀s hP₀i e z
    exact abs_trace_gap_le_trace_defect hM hMc hPb hPbc
      (eigBlock_projector_of_commutes hP₀i e hP₀c z) (hnear z hz).1 (hnear z hz).2
  have hWeighted (z : ℝ) (hz : z ∈ values) :
      |z * (Matrix.trace (B z P) - Matrix.trace (B z P₀))| ≤
        (2 * b) * Matrix.trace (B z P - B z P * B z P) := by
    rw [abs_mul]
    obtain ⟨i, _, hEq⟩ := Finset.mem_image.1 hz
    have hzcap : |z| ≤ b := hEq ▸ hcap i
    calc
      _ ≤ |z| * (2 * Matrix.trace (B z P - B z P * B z P)) :=
        mul_le_mul_of_nonneg_left (hGap z hz) (abs_nonneg _)
      _ ≤ b * (2 * Matrix.trace (B z P - B z P * B z P)) :=
        mul_le_mul_of_nonneg_right hzcap ((abs_nonneg _).trans (hGap z hz))
      _ = _ := by ring
  rw [trace_diagonal_mul_eq_sum_blocks, trace_diagonal_mul_eq_sum_blocks, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hγsq : γ ^ 2 ≠ 0 := pow_ne_zero _ hγ.ne'
  calc
    _ ≤ ∑ z ∈ values, |z * (Matrix.trace (B z P) - Matrix.trace (B z P₀))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ values, (2 * b) * Matrix.trace (B z P - B z P * B z P) :=
      Finset.sum_le_sum hWeighted
    _ = (2 * b) * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x : ℝ => (2 * b) * x) (trace_block_defects_eq_offBlock e hPs hPi)
    _ = (2 * b / γ ^ 2) * (γ ^ 2 * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2)) := by
      field_simp [hγsq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (offBlock_sq_le_commutator_sq e P hγ hgap) (by positivity)

private theorem exists_eigenvalue_gap (e : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i j, e i ≠ e j → γ ≤ |e i - e j| := by
  classical
  let f (p : Fin n × Fin n) := |e p.1 - e p.2|
  let indices := Finset.univ.filter fun p : Fin n × Fin n => e p.1 ≠ e p.2
  by_cases hh : indices.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image indices f hh
    refine ⟨f p, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.1 hp).2), ?_⟩
    intro i j hij
    exact hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  · refine ⟨1, zero_lt_one, fun i j hij => False.elim (hh ?_)⟩
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩

private theorem trace_gram_eq_sum_squares (X : Weight k n) :
    Matrix.trace (X * Xᵀ) = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem sum_squares_orthogonal_conjugation (U : Weight n n) (hU : U * Uᵀ = 1)
    (X : Weight n n) :
    (∑ i, ∑ j, ((Uᵀ * X * U) i j) ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  rw [← trace_gram_eq_sum_squares, ← trace_gram_eq_sum_squares,
    Matrix.transpose_mul (Uᵀ * X) U, Matrix.transpose_mul Uᵀ X, Matrix.transpose_transpose]
  have hEq : Uᵀ * X * U * (Uᵀ * (Xᵀ * U)) = Uᵀ * X * (U * Uᵀ) * Xᵀ * U := by
    simp only [Matrix.mul_assoc]
  rw [hEq, hU, Matrix.mul_one, Matrix.mul_assoc Uᵀ X Xᵀ, Matrix.trace_mul_cycle,
    hU, Matrix.one_mul]

/-- The trace gap near a commuting orthogonal projector has a quadratic commutator bound
for every real symmetric matrix, including repeated eigenvalues. -/
theorem eventually_trace_gap_le_commutator {A P₀ : Weight n n} (hA : A.IsSymm)
    (hP₀s : P₀.IsSymm) (hP₀i : P₀ * P₀ = P₀) (hP₀c : A * P₀ = P₀ * A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in 𝓝 P₀, P.IsSymm → P * P = P →
      |Matrix.trace (A * P) - Matrix.trace (A * P₀)| ≤
        C * ∑ i, ∑ j, ((A * P - P * A) i j) ^ 2 := by
  classical
  have hAh : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let U : Weight n n := hAh.eigenvectorUnitary
  let e := hAh.eigenvalues
  let D := Matrix.diagonal e
  let compressA (P : Weight n n) := Uᵀ * P * U
  let b := ∑ i, |e i|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcap (i : Fin n) : |e i| ≤ b := Finset.single_le_sum (fun j _ => abs_nonneg (e j)) (Finset.mem_univ i)
  obtain ⟨γ, hγ, hgap⟩ := exists_eigenvalue_gap e
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_mul_star_self hAh.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hSpec : A = U * D * Uᵀ := by
    simpa only [U, D, e, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hAh.spectral_theorem
  have hLeft (P : Weight n n) : D * compressA P = compressA (A * P) := by
    have hE : D * Uᵀ = Uᵀ * A := by
      rw [hSpec, ← Matrix.mul_assoc Uᵀ (U * D) Uᵀ, ← Matrix.mul_assoc Uᵀ U D, hUtU, Matrix.one_mul]
    simp only [compressA, ← Matrix.mul_assoc, hE]
  have hRight (P : Weight n n) : compressA P * D = compressA (P * A) := by
    have hE : U * D = A * U := by
      rw [hSpec, Matrix.mul_assoc (U * D) Uᵀ U, hUtU, Matrix.mul_one]
    simp only [compressA, Matrix.mul_assoc, hE]
  have hCom (P : Weight n n) : D * compressA P - compressA P * D = compressA (A * P - P * A) := by
    rw [hLeft, hRight]
    simp only [compressA, Matrix.mul_sub, Matrix.sub_mul]
  have hTr (P : Weight n n) : Matrix.trace (D * compressA P) = Matrix.trace (A * P) := by
    rw [hLeft]
    change Matrix.trace (Uᵀ * (A * P) * U) = Matrix.trace (A * P)
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hSym {P : Weight n n} (hp : P.IsSymm) : (compressA P).IsSymm := by
    simp only [Matrix.IsSymm, compressA, Matrix.transpose_mul, Matrix.transpose_transpose,
      hp.eq, Matrix.mul_assoc]
  have hIdem {P : Weight n n} (hp : P * P = P) : compressA P * compressA P = compressA P := by
    have hEq : Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * (U * Uᵀ) * P * U := by
      simp only [Matrix.mul_assoc]
    change Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * U
    rw [hEq, hUU, Matrix.mul_one, Matrix.mul_assoc Uᵀ P P, hp]
  have hComm₀ : D * compressA P₀ = compressA P₀ * D := by rw [hLeft, hRight, hP₀c]
  have hCont : Continuous compressA := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ⟨2 * b / γ ^ 2, by positivity, ?_⟩
  have hev := (hCont.tendsto P₀).eventually
    (eventually_trace_diag_gap_le_commutator e hb hcap hγ hgap (hSym hP₀s) (hIdem hP₀i) hComm₀)
  filter_upwards [hev] with P h hp hi
  have hFinal := h (hSym hp) (hIdem hi)
  change |Matrix.trace (D * compressA P) - Matrix.trace (D * compressA P₀)| ≤
    (2 * b / γ ^ 2) * ∑ i, ∑ j, ((D * compressA P - compressA P * D) i j) ^ 2 at hFinal
  simpa only [hTr, hCom, compressA, sum_squares_orthogonal_conjugation U hUU] using hFinal

private theorem trace_nonneg_of_posSemidef {M : Weight n n} (hM : M.PosSemidef) :
    0 ≤ Matrix.trace M := by
  apply Finset.sum_nonneg
  intro i _
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hM.2 (Pi.single i 1)

private def frobeniusSq (X : Weight k n) : ℝ := ∑ i, ∑ j, X i j ^ 2

private theorem frobeniusSq_nonneg (X : Weight k n) : 0 ≤ frobeniusSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobeniusSq_mul_le {m : ℕ} (X : Weight k n) (Y : Weight n m) :
    frobeniusSq (X * Y) ≤ frobeniusSq X * frobeniusSq Y := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ l, (X i l) ^ 2) * (∑ l, (Y l j) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => X i l) (fun l => Y l j)
    _ = _ := by
      simp only [← Finset.mul_sum, frobeniusSq]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]

private theorem frame_projection_symm (Q : Weight k n) : (Qᵀ * Q).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem frame_projection_idem (Q : Weight k n) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * Q := by
  rw [← Matrix.mul_assoc (Qᵀ * Q) Qᵀ Q, Matrix.mul_assoc Qᵀ Q Qᵀ, hQ, Matrix.mul_one]

private theorem projector_right_cross_sq {A : Weight n n} (hA : A.IsSymm) (Q : Weight k n)
    (hQ : Q * Qᵀ = 1) :
    let P := Qᵀ * Q
    frobeniusSq (A * P - P * A) = 2 * frobeniusSq (Q * A * (1 - P)) := by
  let P := Qᵀ * Q
  let Z := P * A * (1 - P)
  let X := Q * A * (1 - P)
  have hP : Pᵀ = P := (frame_projection_symm Q).eq
  have hPi : P * P = P := frame_projection_idem Q hQ
  have hPC : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
  have hZt : Zᵀ = (1 - P) * A * P := by
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP, hA.eq,
      Matrix.mul_assoc]
  have hComm : A * P - P * A = Zᵀ - Z := by
    rw [hZt]
    dsimp only [Z]
    noncomm_ring
  have hZZ : Z * Z = 0 := by
    have he : Z * Z = P * A * ((1 - P) * P) * A * (1 - P) := by
      simp only [Z, Matrix.mul_assoc]
    rw [he, hPC, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hZtZt : Zᵀ * Zᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using congrArg Matrix.transpose hZZ
  have hCross : Z = Qᵀ * X := by simp only [X, Z, P, Matrix.mul_assoc]
  change frobeniusSq (A * P - P * A) = 2 * frobeniusSq X
  calc
    _ = 2 * frobeniusSq Z := by
      rw [hComm]
      simp only [frobeniusSq, ← trace_gram_eq_sum_squares, Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, hZZ, hZtZt, Matrix.trace_sub,
        Matrix.trace_zero, Matrix.trace_add, sub_zero, zero_sub, sub_neg_eq_add, two_mul]
      rw [Matrix.trace_mul_comm Zᵀ Z]
    _ = _ := by
      have hIsom : (Qᵀ * X) * (Qᵀ * X)ᵀ = Qᵀ * (X * Xᵀ) * Q := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      simp only [frobeniusSq, ← trace_gram_eq_sum_squares, hCross, hIsom, Matrix.trace_mul_cycle,
        hQ, Matrix.one_mul]

private theorem frame_projection_commutes_of_cross_zero {A : Weight n n} (hA : A.IsSymm)
    (Q : Weight k n) (hZ : Q * A * (1 - Qᵀ * Q) = 0) : A * (Qᵀ * Q) = (Qᵀ * Q) * A := by
  let P := Qᵀ * Q
  have h₁ : P * A * (1 - P) = 0 := by
    have he : P * A * (1 - P) = Qᵀ * (Q * A * (1 - P)) := by
      simp only [P, Matrix.mul_assoc]
    rw [he, hZ, Matrix.mul_zero]
  have h₂ : (1 - P) * A * P = 0 := by
    have hP : Pᵀ = P := (frame_projection_symm Q).eq
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_zero, hP, hA.eq, Matrix.mul_assoc] using
      congrArg Matrix.transpose h₁
  apply sub_eq_zero.mp
  change A * P - P * A = 0
  calc
    _ = (1 - P) * A * P - P * A * (1 - P) := by noncomm_ring
    _ = _ := by rw [h₁, h₂, sub_self]

private theorem projector_complement_sq_le (Q : Weight k n) (hQ : Q * Qᵀ = 1) :
    frobeniusSq (1 - Qᵀ * Q) ≤ (n : ℝ) := by
  let P := Qᵀ * Q
  have hSym : P.IsSymm := frame_projection_symm Q
  have hId : P * P = P := frame_projection_idem Q hQ
  have hs : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hId]
    abel
  change frobeniusSq (1 - P) ≤ _
  simp only [frobeniusSq, ← trace_gram_eq_sum_squares, Matrix.transpose_sub,
    Matrix.transpose_one, hSym.eq, hs, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    sub_le_self_iff]
  exact trace_nonneg_of_posSemidef (posSemidef_of_symmetric_idempotent hSym hId)

private theorem endpoint_commutator_le_residual {A : Weight n n} (hA : A.PosDef) (Y Q : Weight k n)
    (hQ : Q * Qᵀ = 1) (hSupport : Y * (Qᵀ * Q) = Y) :
    let P := Qᵀ * Q
    frobeniusSq (A * P - P * A) ≤ (2 * frobeniusSq A * n) * frobeniusSq (Y * A⁻¹ - Q) := by
  let P := Qᵀ * Q
  let L := Y * A⁻¹ - Q
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hL : Q * A * (1 - P) = -(L * A * (1 - P)) := by
    have hY : Y * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hSupport, sub_self]
    simp only [L, Matrix.sub_mul, Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit,
      hY, zero_sub, neg_neg]
  have hneg (X : Weight k n) : frobeniusSq (-X) = frobeniusSq X := by
    simp only [frobeniusSq, Matrix.neg_apply, neg_sq]
  change frobeniusSq (A * P - P * A) ≤ _ * frobeniusSq L
  rw [projector_right_cross_sq hAs Q hQ]
  change 2 * frobeniusSq (Q * A * (1 - P)) ≤ _
  rw [hL, hneg]
  have hbound := frobeniusSq_mul_le (L * A) (1 - P)
  have hfirst := frobeniusSq_mul_le L A
  have hnext := mul_le_mul hfirst (projector_complement_sq_le Q hQ)
    (frobeniusSq_nonneg _) (mul_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _))
  calc
    _ ≤ 2 * (frobeniusSq (L * A) * frobeniusSq (1 - P)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ 2 * ((frobeniusSq L * frobeniusSq A) * n) := mul_le_mul_of_nonneg_left hnext (by norm_num)
    _ = _ := by ring

/-- In a neighborhood of a stationary polar frame, the endpoint energy gap is bounded
by a constant times the squared feedforward residual. -/
theorem eventually_endpoint_energy_gap_le_residual {A : Weight n n} (hA : A.PosDef)
    {Q₀ : Weight k n} (hQ₀ : Q₀ * Q₀ᵀ = 1) (hZ₀ : Q₀ * A * (1 - Q₀ᵀ * Q₀) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q in 𝓝 Q₀, ∀ (Y : Weight k n) (R : Weight k k),
      Q * Qᵀ = 1 → Y * Qᵀ = R → Y * (Qᵀ * Q) = Y →
      |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤
      C * ∑ i, ∑ j, (Y * A⁻¹ - Q) i j ^ 2 := by
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  obtain ⟨C, hC, hev⟩ := eventually_trace_gap_le_commutator hAs
    (frame_projection_symm Q₀) (frame_projection_idem Q₀ hQ₀)
    (frame_projection_commutes_of_cross_zero hAs Q₀ hZ₀)
  have hProj : Continuous (fun Q : Weight k n => Qᵀ * Q) := continuous_id.matrix_transpose.matrix_mul continuous_id
  have hNear := (hProj.tendsto Q₀).eventually hev
  obtain ⟨Aroot, hRoot⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA.posSemidef
  let b := frobeniusSq Aroot
  have hAcap : (b • (1 : Weight n n) - A).PosSemidef := by
    simpa only [b, frobeniusSq, hRoot, Matrix.conjTranspose_eq_transpose_of_trivial] using gram_le_frobenius_sq Aroot
  let c := 2 * frobeniusSq A * n
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg (by norm_num) (frobeniusSq_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨(b + C * c) / 2, div_nonneg (add_nonneg (frobeniusSq_nonneg _) (mul_nonneg hC hc)) (by norm_num), ?_⟩
  filter_upwards [hNear] with Q h Y R hQ hYQ hSupport
  let P := Qᵀ * Q
  let L := Y * A⁻¹ - Q
  have hGap : |Matrix.trace (A * P) - Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ C * (c * frobeniusSq L) := by
    exact (h (frame_projection_symm Q) (frame_projection_idem Q hQ)).trans
      (mul_le_mul_of_nonneg_left (endpoint_commutator_le_residual hA Y Q hQ hSupport) hC)
  have hTrace : Matrix.trace (L * A * Lᵀ) ≤ b * frobeniusSq L := by
    have hB := trace_nonneg_of_posSemidef (hAcap.mul_mul_conjTranspose_same L)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg, trace_gram_eq_sum_squares, frobeniusSq] using hB
  have hTrNonneg : 0 ≤ Matrix.trace (L * A * Lᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_nonneg_of_posSemidef (hA.posSemidef.mul_mul_conjTranspose_same L)
  rw [endpoint_potential_square hA Y Q hYQ]
  change |(1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) - (1 / 2 : ℝ) * Matrix.trace (A * P) +
    (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ ((b + C * c) / 2) * frobeniusSq L
  have he : (1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) - (1 / 2 : ℝ) * Matrix.trace (A * P) +
      (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀)) =
      (1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) -
      (1 / 2 : ℝ) * (Matrix.trace (A * P) - Matrix.trace (A * (Q₀ᵀ * Q₀))) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hTrNonneg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [hTrace, hGap]

private theorem frobeniusSq_neg (X : Weight k n) : frobeniusSq (-X) = frobeniusSq X := by
  simp only [frobeniusSq, Matrix.neg_apply, neg_sq]

private theorem frobeniusSq_smul (c : ℝ) (X : Weight k n) :
    frobeniusSq (c • X) = c ^ 2 * frobeniusSq X := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem frobeniusSq_add_le (X Y : Weight k n) :
    frobeniusSq (X + Y) ≤ 2 * (frobeniusSq X + frobeniusSq Y) := by
  unfold frobeniusSq
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.add_apply]
  nlinarith only [sq_nonneg (X i j - Y i j)]

private theorem trace_sq_le_frobeniusSq (M : Weight k k) :
    Matrix.trace M ^ 2 ≤ (k : ℝ) * frobeniusSq M := by
  have hs : (∑ i, M i i ^ 2) ≤ frobeniusSq M := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ i)
  calc
    _ ≤ (k : ℝ) * ∑ i, M i i ^ 2 := by
      simpa only [Matrix.trace, Matrix.diag_apply, one_mul, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) (fun i => M i i)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

private theorem trace_weighted_average_gap {R N S : Weight k k} (hR : R.PosSemidef)
    (hN : N.IsSymm) (hS : S.IsSymm) {q c : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ 1 - q) (hc : 0 < c)
    (hNlow : (N - c • (1 : Weight k k)).PosSemidef)
    (hSlow : (S - c • (1 : Weight k k)).PosSemidef)
    (hSquare : R * R = q • (N * N) + (1 - q) • (S * S)) :
    |Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤
      (1 + (k : ℝ) * (q * (1 - q)) ^ 2 / c ^ 2) * frobeniusSq (N - S) := by
  let L := q • N + (1 - q) • S
  let D := frobeniusSq (N - S)
  let C := ((k : ℝ) * (q * (1 - q)) ^ 2) / c ^ 2
  have hL : L.IsSymm := (hN.smul _).add (hS.smul _)
  have hLf : (L - c • (1 : Weight k k)).PosSemidef := by
    have hp := (psd_scale hNlow hq).add (psd_scale hSlow hε)
    have hE : q • (N - c • (1 : Weight k k)) + (1 - q) • (S - c • 1) = L - c • 1 := by
      dsimp [L]
      module
    rwa [hE] at hp
  have hSq : R * R - L * L = (q * (1 - q)) • ((N - S) * (N - S)) := by
    rw [hSquare]
    exact square_weighted_mean_defect q N S
  have hSyl : frobeniusSq (R - L) ≤ frobeniusSq (R * R - L * L) / c ^ 2 :=
    sylvester_gap_frobenius_sq hL hR hc hLf
  rw [hSq, frobeniusSq_smul] at hSyl
  have hFrob : frobeniusSq (R - L) ≤ ((q * (1 - q)) ^ 2 * D ^ 2) / c ^ 2 := by
    apply hSyl.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [D, pow_two] using mul_le_mul_of_nonneg_left
      (frobeniusSq_mul_le (N - S) (N - S)) (sq_nonneg (q * (1 - q)))
  have hTrace : Matrix.trace (R - L) ^ 2 ≤ C * D ^ 2 := by
    calc
      _ ≤ (k : ℝ) * frobeniusSq (R - L) := trace_sq_le_frobeniusSq _
      _ ≤ (k : ℝ) * ((q * (1 - q)) ^ 2 * D ^ 2 / c ^ 2) :=
        mul_le_mul_of_nonneg_left hFrob (Nat.cast_nonneg _)
      _ = _ := by dsimp [C]; ring
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC2 : C ≤ (1 + C) ^ 2 := by nlinarith only [hC, sq_nonneg C]
  have hAbs : |Matrix.trace (R - L)| ≤ (1 + C) * D := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (by positivity) (frobeniusSq_nonneg _))
    rw [mul_pow]
    exact hTrace.trans (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
  have hEq := Matrix.trace_sub R L
  simp only [L, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hEq
  have he : Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S = Matrix.trace (R - L) :=
    by linarith only [hEq]
  simpa only [he, C, D] using hAbs

private theorem frobeniusSq_three_mul_le {m p : ℕ} (X : Weight k n) (Y : Weight n m)
    (Z : Weight m p) : frobeniusSq (X * Y * Z) ≤ frobeniusSq X * frobeniusSq Y * frobeniusSq Z :=
  (frobeniusSq_mul_le (X * Y) Z).trans
    (mul_le_mul_of_nonneg_right (frobeniusSq_mul_le X Y) (frobeniusSq_nonneg Z))

private theorem inverse_sub_eq_sandwich {N S : Weight k k} (hN : N.PosDef) (hS : S.PosDef) :
    N⁻¹ - S⁻¹ = N⁻¹ * (S - N) * S⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc N⁻¹ S S⁻¹,
    Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.mul_one,
    Matrix.nonsing_inv_mul N hN.det_pos.ne'.isUnit, Matrix.one_mul]

private theorem frobeniusSq_diff_le_inverse_diff {N S : Weight k k} (hN : N.PosDef) (hS : S.PosDef) :
    frobeniusSq (N - S) ≤ frobeniusSq N * frobeniusSq (N⁻¹ - S⁻¹) * frobeniusSq S := by
  have hE : N - S = N * (S⁻¹ - N⁻¹) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc N S⁻¹ S,
      Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit, Matrix.mul_one,
      Matrix.mul_nonsing_inv N hN.det_pos.ne'.isUnit, Matrix.one_mul]
  rw [hE]
  simpa only [← neg_sub N⁻¹ S⁻¹, frobeniusSq_neg] using frobeniusSq_three_mul_le N (S⁻¹ - N⁻¹) S

private theorem frobeniusSq_square_diff_le (N S : Weight k k) :
    frobeniusSq (S * S - N * N) ≤ 2 * (frobeniusSq S + frobeniusSq N) * frobeniusSq (N - S) := by
  have hE : S * S - N * N = S * (S - N) + (S - N) * N := by noncomm_ring
  rw [hE]
  calc
    _ ≤ 2 * (frobeniusSq (S * (S - N)) + frobeniusSq ((S - N) * N)) := frobeniusSq_add_le _ _
    _ ≤ 2 * (frobeniusSq S * frobeniusSq (S - N) + frobeniusSq (S - N) * frobeniusSq N) :=
      mul_le_mul_of_nonneg_left (add_le_add (frobeniusSq_mul_le _ _) (frobeniusSq_mul_le _ _)) (by norm_num)
    _ = _ := by rw [← neg_sub N S, frobeniusSq_neg]; ring

/-- The strict potential differs quadratically from the polar endpoint potential. Its
feedforward polar residual is controlled by the strict feedforward and inverse-root residuals. -/
theorem strict_polar_error_bounds (A : Weight n n) {q c b : ℝ}
    (hq : 0 ≤ q) (hε : 0 ≤ 1 - q) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Weight k n) {R N S : Weight k k},
      R.PosDef → N.PosDef → S.PosDef →
      (N - c • (1 : Weight k k)).PosSemidef → (S - c • (1 : Weight k k)).PosSemidef →
      R * R = q • (N * N) + (1 - q) • (S * S) →
      (∑ i, ∑ j, N i j ^ 2) ≤ b → (∑ i, ∑ j, S i j ^ 2) ≤ b →
      (∑ i, ∑ j, N⁻¹ i j ^ 2) ≤ b → (∑ i, ∑ j, R⁻¹ i j ^ 2) ≤ b →
      (∑ i, ∑ j, Y i j ^ 2) ≤ b →
      (|Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤
        C * ∑ i, ∑ j, (N⁻¹ - S⁻¹) i j ^ 2) ∧
      (∑ i, ∑ j, (Y * A⁻¹ - R⁻¹ * Y) i j ^ 2) ≤
        C * ((∑ i, ∑ j, (Y * A⁻¹ - N⁻¹ * Y) i j ^ 2) + (∑ i, ∑ j, (N⁻¹ - S⁻¹) i j ^ 2)) := by
  let a₁ := 1 + (k : ℝ) * (q * (1 - q)) ^ 2 / c ^ 2
  let a₂ := (1 - q) ^ 2 * (4 * b) / c ^ 2
  let g := 2 * b ^ 3 * a₂ * b ^ 2
  let C := a₁ * b ^ 2 + (2 + g)
  have h₁ : 0 ≤ a₁ := by dsimp only [a₁]; positivity
  have h₂ : 0 ≤ a₂ := by dsimp only [a₂]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Y R N S hR hN hS hNlow hSlow hSquare hNb hSb hNinvb hRinvb hYb
  change frobeniusSq N ≤ b at hNb
  change frobeniusSq S ≤ b at hSb
  let j := frobeniusSq (N⁻¹ - S⁻¹)
  let d := frobeniusSq (N - S)
  let x := frobeniusSq (Y * A⁻¹ - N⁻¹ * Y)
  have hj : 0 ≤ j := frobeniusSq_nonneg _
  have hx : 0 ≤ x := frobeniusSq_nonneg _
  have hNs : N.IsSymm := by simpa using hN.isHermitian.eq
  have hSs : S.IsSymm := by simpa using hS.isHermitian.eq
  have hD : d ≤ b ^ 2 * j := by
    calc
      d ≤ frobeniusSq N * j * frobeniusSq S := frobeniusSq_diff_le_inverse_diff hN hS
      _ ≤ b * j * b :=
        mul_le_mul (mul_le_mul_of_nonneg_right hNb hj) hSb (frobeniusSq_nonneg _) (mul_nonneg hb hj)
      _ = _ := by ring
  constructor
  · change _ ≤ C * j
    have hGap := trace_weighted_average_gap hR.posSemidef hNs hSs hq hε hc hNlow hSlow hSquare
    calc
      _ ≤ a₁ * d := hGap
      _ ≤ a₁ * (b ^ 2 * j) := mul_le_mul_of_nonneg_left hD h₁
      _ = (a₁ * b ^ 2) * j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2 + g)) hj
  · change frobeniusSq (Y * A⁻¹ - R⁻¹ * Y) ≤ C * (x + j)
    have hRN : frobeniusSq (R - N) ≤ a₂ * d := by
      have hDiff : R * R - N * N = (1 - q) • (S * S - N * N) := by rw [hSquare]; module
      have hSyl : frobeniusSq (R - N) ≤ frobeniusSq (R * R - N * N) / c ^ 2 :=
        sylvester_gap_frobenius_sq hNs hR.posSemidef hc hNlow
      have hSd : frobeniusSq (S * S - N * N) ≤ (4 * b) * d := by
        apply (frobeniusSq_square_diff_le N S).trans
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hNb, hSb]) (frobeniusSq_nonneg _)
      rw [hDiff, frobeniusSq_smul] at hSyl
      calc
        _ ≤ (1 - q) ^ 2 * frobeniusSq (S * S - N * N) / c ^ 2 := hSyl
        _ ≤ (1 - q) ^ 2 * ((4 * b) * d) / c ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSd (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by dsimp only [a₂]; ring
    have hInvDiff : frobeniusSq ((N⁻¹ - R⁻¹) * Y) ≤ b ^ 3 * (a₂ * (b ^ 2 * j)) := by
      rw [inverse_sub_eq_sandwich hN hR]
      calc
        _ ≤ (frobeniusSq N⁻¹ * frobeniusSq (R - N) * frobeniusSq R⁻¹) * frobeniusSq Y :=
          (frobeniusSq_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (frobeniusSq_three_mul_le _ _ _) (frobeniusSq_nonneg _))
        _ ≤ (b * (a₂ * (b ^ 2 * j)) * b) * b := by
          have hRd := hRN.trans (mul_le_mul_of_nonneg_left hD h₂)
          have hNM := mul_le_mul hNinvb hRd (frobeniusSq_nonneg _) hb
          have hNR := mul_le_mul hNM hRinvb (frobeniusSq_nonneg _) (by positivity)
          exact mul_le_mul hNR hYb (frobeniusSq_nonneg _) (by positivity)
        _ = _ := by ring
    have hEq : Y * A⁻¹ - R⁻¹ * Y = (Y * A⁻¹ - N⁻¹ * Y) + (N⁻¹ - R⁻¹) * Y := by
      rw [Matrix.sub_mul]
      abel
    rw [hEq]
    have htwoC : 2 ≤ C := by dsimp only [C]; linarith only [hg, mul_nonneg h₁ (sq_nonneg b)]
    have hgC : g ≤ C := by dsimp only [C]; linarith only [mul_nonneg h₁ (sq_nonneg b)]
    calc
      _ ≤ 2 * (x + frobeniusSq ((N⁻¹ - R⁻¹) * Y)) := frobeniusSq_add_le _ _
      _ ≤ 2 * (x + b ^ 3 * (a₂ * (b ^ 2 * j))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hInvDiff x) (by norm_num)
      _ = 2 * x + g * j := by dsimp only [g]; ring
      _ ≤ C * x + C * j := add_le_add (mul_le_mul_of_nonneg_right htwoC hx)
        (mul_le_mul_of_nonneg_right hgC hj)
      _ = _ := by rw [mul_add]

/-- The strict potential gap near a stationary polar frame is bounded by the sum of the
squared feedforward gradient and the squared symmetric-coordinate gradient. The constant is
uniform for the stated positive floors and Frobenius caps. -/
theorem eventually_strict_energy_gap_le_residual {A : Weight n n} (hA : A.PosDef)
    {Q₀ : Weight k n} (hQ₀ : Q₀ * Q₀ᵀ = 1) (hZ₀ : Q₀ * A * (1 - Q₀ᵀ * Q₀) = 0)
    {q c b : ℝ} (hq : 0 ≤ q) (hε : 0 < 1 - q) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q in 𝓝 Q₀, ∀ (Y : Weight k n) {R N S : Weight k k},
      R.PosDef → N.PosDef → S.PosDef → Q = R⁻¹ * Y → Y * Yᵀ = R * R →
      (N - c • (1 : Weight k k)).PosSemidef → (S - c • (1 : Weight k k)).PosSemidef →
      R * R = q • (N * N) + (1 - q) • (S * S) →
      (∑ i, ∑ j, N i j ^ 2) ≤ b → (∑ i, ∑ j, S i j ^ 2) ≤ b →
      (∑ i, ∑ j, N⁻¹ i j ^ 2) ≤ b → (∑ i, ∑ j, R⁻¹ i j ^ 2) ≤ b →
      (∑ i, ∑ j, Y i j ^ 2) ≤ b →
      |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - q * Matrix.trace N -
        (1 - q) * Matrix.trace S + (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤
      C * ((∑ i, ∑ j, (Y * A⁻¹ - N⁻¹ * Y) i j ^ 2) +
        (∑ i, ∑ j, (((1 - q) / 2) • (N⁻¹ - S⁻¹)) i j ^ 2)) := by
  obtain ⟨C₁, hC₁, hNear⟩ := eventually_endpoint_energy_gap_le_residual hA hQ₀ hZ₀
  obtain ⟨C₂, hC₂, hPolar⟩ := strict_polar_error_bounds (k := k) A hq hε.le hc hb
  let cε := (2 / (1 - q)) ^ 2
  let C₃ := C₁ * C₂ + C₂
  have hcε : 0 ≤ cε := sq_nonneg _
  have hC₃ : 0 ≤ C₃ := add_nonneg (mul_nonneg hC₁ hC₂) hC₂
  refine ⟨C₃ * (1 + cε), mul_nonneg hC₃ (by positivity), ?_⟩
  filter_upwards [hNear] with Q hQ Y R N S hR hN hS hQeq hYY hNlo hSlo hSquare hNb hSb hNinvb hRinvb hYb
  have hGram : Q * Qᵀ = 1 ∧ Y * Qᵀ = R := by
    rw [hQeq]
    exact polar_rectangular_gram hR Y hYY
  have hYeq : R * Q = Y := by rw [hQeq, Matrix.mul_nonsing_inv_cancel_left R Y hR.det_pos.ne'.isUnit]
  have hSupport : Y * (Qᵀ * Q) = Y := by rw [← Matrix.mul_assoc, hGram.2, hYeq]
  have hEnd := hQ Y R hGram.1 hGram.2 hSupport
  let J := ((1 - q) / 2) • (N⁻¹ - S⁻¹)
  let gY := frobeniusSq (Y * A⁻¹ - N⁻¹ * Y)
  let gT := frobeniusSq J
  let j := frobeniusSq (N⁻¹ - S⁻¹)
  have hgY : 0 ≤ gY := frobeniusSq_nonneg _
  have hgT : 0 ≤ gT := frobeniusSq_nonneg _
  have hj : 0 ≤ j := frobeniusSq_nonneg _
  have hScale : j = cε * gT := by
    have hEq : gT = ((1 - q) / 2) ^ 2 * j := frobeniusSq_smul _ _
    have hCoef : cε * ((1 - q) / 2) ^ 2 = 1 := by
      dsimp only [cε]
      field_simp [hε.ne']
    rw [hEq, ← mul_assoc, hCoef, one_mul]
  obtain ⟨hgap, hgrad⟩ := hPolar Y hR hN hS hNlo hSlo hSquare hNb hSb hNinvb hRinvb hYb
  change frobeniusSq (Y * A⁻¹ - R⁻¹ * Y) ≤ C₂ * (gY + j) at hgrad
  have hGrad : frobeniusSq (Y * A⁻¹ - Q) ≤ C₂ * (gY + j) := by rwa [hQeq]
  have hBase : |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ (C₁ * C₂) * (gY + j) :=
    hEnd.trans ((mul_le_mul_of_nonneg_left hGrad hC₁).trans_eq (by ring))
  have hErr : |Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤ C₂ * j := hgap
  have he : (1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - q * Matrix.trace N -
        (1 - q) * Matrix.trace S + (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀)) =
      ((1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))) +
      (Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S) := by ring
  rw [he]
  change _ ≤ C₃ * (1 + cε) * (gY + gT)
  refine (abs_add_le _ _).trans ((add_le_add hBase hErr).trans ?_)
  calc
    (C₁ * C₂) * (gY + j) + C₂ * j ≤ (C₁ * C₂) * (gY + j) + C₂ * (gY + j) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgY) hC₂) _
    _ = C₃ * (gY + j) := by dsimp only [C₃]; ring
    _ = C₃ * (gY + cε * gT) := by rw [hScale]
    _ ≤ C₃ * ((1 + cε) * (gY + gT)) := by
      apply mul_le_mul_of_nonneg_left _ hC₃
      nlinarith only [mul_nonneg hcε hgY, hgT]
    _ = _ := by ring

end HebbianPCA
