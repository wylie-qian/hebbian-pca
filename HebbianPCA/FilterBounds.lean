import HebbianPCA.Bounds
import HebbianPCA.Compactification
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Uniform bounds and decay estimates for the covariance-weighted filters. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

private def pairing {a b : ℕ} (X Y : Weight a b) : ℝ := Matrix.trace (Xᵀ * Y)

private theorem pairing_comm {a b : ℕ} (X Y : Weight a b) : pairing X Y = pairing Y X := by
  unfold pairing
  rw [← Matrix.trace_transpose (Xᵀ * Y), Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem pairing_add {a b : ℕ} (X Y Z : Weight a b) :
    pairing X (Y + Z) = pairing X Y + pairing X Z := by
  simp only [pairing, Matrix.mul_add, Matrix.trace_add]

private theorem pairing_sub {a b : ℕ} (X Y Z : Weight a b) :
    pairing X (Y - Z) = pairing X Y - pairing X Z := by
  simp only [pairing, Matrix.mul_sub, Matrix.trace_sub]

private theorem pairing_smul {a b : ℕ} (c : ℝ) (X Y : Weight a b) :
    pairing X (c • Y) = c * pairing X Y := by
  simp only [pairing, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private theorem pairing_neg {a b : ℕ} (X Y : Weight a b) : pairing X (-Y) = -pairing X Y := by
  simp only [pairing, Matrix.mul_neg, Matrix.trace_neg]

private theorem pairing_self {a b : ℕ} (X : Weight a b) :
    pairing X X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [pairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem pairing_nonneg {a b : ℕ} (X : Weight a b) : 0 ≤ pairing X X := by
  rw [pairing_self]
  positivity

private def filterResidual (q : ℝ) (A : Weight n n) (G : Weight k n) : Weight n n :=
  Gᵀ * G - q • A

private theorem filterResidual_symm (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    (filterResidual q A G).IsSymm := by
  change _ᵀ = _
  simp only [filterResidual, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, hA.eq]

/-- Quartic potential for the polynomial filter equation. -/
noncomputable def filterPotential (q : ℝ) (A : Weight n n) (G : Weight k n) : ℝ :=
  Matrix.trace (filterResidual q A G * filterResidual q A G) / 4

/-- Its Frobenius gradient. -/
def filterGradient (q : ℝ) (A : Weight n n) (G : Weight k n) : Weight k n :=
  G * filterResidual q A G

private theorem four_filterPotential (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    4 * filterPotential q A G = pairing (filterResidual q A G) (filterResidual q A G) := by
  rw [filterPotential, pairing, (filterResidual_symm q hA G).eq]
  ring

private theorem hasDerivWithinAt_filterPotential {q : ℝ} {A : Weight n n} (hA : A.IsSymm)
    {G : ℝ → Weight k n} {J : Weight k n} {s : Set ℝ} {u : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun x => G x i j) (J i j) s u) :
    HasDerivWithinAt (fun x => filterPotential q A (G x))
      (pairing (filterGradient q A (G u)) J) s u := by
  let B := fun x => filterResidual q A (G x)
  let dB := Jᵀ * G u + (G u)ᵀ * J
  have hBt : (B u)ᵀ = B u := (filterResidual_symm q hA (G u)).eq
  have hdB (i j : Fin n) : HasDerivWithinAt (fun x => B x i j) (dB i j) s u :=
    (hasDerivWithinAt_matrix_mul_apply (X := fun x => (G x)ᵀ) (X' := Jᵀ)
      (fun a b => hd b a) hd i j).sub_const ((q • A) i j)
  have hBB : HasDerivWithinAt (fun x => Matrix.trace (B x * B x))
      (Matrix.trace (dB * B u + B u * dB)) s u :=
    HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hasDerivWithinAt_matrix_mul_apply hdB hdB i i
  have hTrace : Matrix.trace (B u * (Jᵀ * G u)) = Matrix.trace (B u * ((G u)ᵀ * J)) := by
    rw [← Matrix.trace_transpose (B u * (Jᵀ * G u)), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hBt, Matrix.trace_mul_comm]
  convert hBB.div_const 4 using 1
  change Matrix.trace ((G u * B u)ᵀ * J) = Matrix.trace (dB * B u + B u * dB) / 4
  rw [Matrix.transpose_mul, hBt, Matrix.mul_assoc, Matrix.trace_add,
    Matrix.trace_mul_comm dB (B u)]
  simp only [dB, Matrix.mul_add, Matrix.trace_add, hTrace]
  ring

/-- Exact quartic energy derivative in the rescaled time. -/
theorem IsSolution.hasDerivWithinAt_filter_potential {τ : ℝ} (hτ : 0 < τ) {A C : Weight n n}
    (hA : A.IsSymm) (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M u
    let G := weightedFilters τ C W M
    let H := filterGradient (2 * τ) A (G u)
    HasDerivWithinAt (fun x => filterPotential (2 * τ) A (G x))
      (-pairing H (K * H) + ((1 - 2 * τ) * u⁻¹) * pairing H (G u)) (Ici 1) u := by
  dsimp only
  let K := scaledInverse τ M u
  let G := weightedFilters τ C W M
  let H := filterGradient (2 * τ) A (G u)
  have hRhs : K * G u * ((2 * τ) • A - (G u)ᵀ * G u) = -(K * H) := by
    simp only [H, filterGradient, filterResidual, Matrix.mul_assoc, ← Matrix.mul_neg, neg_sub]
  have hd := hasDerivWithinAt_filterPotential (q := 2 * τ) hA
    (h.hasDerivWithinAt_compactification hτ hC hCs hu).2
  change HasDerivWithinAt (fun x => filterPotential (2 * τ) A (G x))
    (pairing H (K * G u * ((2 * τ) • A - (G u)ᵀ * G u) + ((1 - 2 * τ) * u⁻¹) • G u)) (Ici 1) u at hd
  simpa only [hRhs, pairing_add, pairing_neg, pairing_smul] using hd

private theorem pairing_sub_left {a b : ℕ} (X Y Z : Weight a b) :
    pairing (X - Y) Z = pairing X Z - pairing Y Z := by
  simp only [pairing, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

private theorem pairing_smul_left {a b : ℕ} (c : ℝ) (X Y : Weight a b) :
    pairing (c • X) Y = c * pairing X Y := by
  simp only [pairing, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem pairing_self_sub {a b : ℕ} (X Y : Weight a b) :
    pairing (X - Y) (X - Y) = pairing X X - 2 * pairing X Y + pairing Y Y := by
  simp only [pairing_sub, pairing_sub_left, pairing_comm Y X]
  ring

private theorem pairing_one (X : Weight n n) : pairing X 1 = Matrix.trace X := by
  rw [pairing, Matrix.mul_one, Matrix.trace_transpose]

private theorem pairing_identity : pairing (1 : Weight n n) 1 = (n : ℝ) := by
  rw [pairing_one, Matrix.trace_one, Fintype.card_fin]

private theorem trace_psd_nonneg {a : ℕ} {P : Weight a a} (hP : P.PosSemidef) : 0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hP.2 (Pi.single i 1)

private theorem psd_smul {a : ℕ} {P : Weight a a} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change _ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, hP.isHermitian.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hP.2 x)

private theorem inverse_floor_of_frobenius_bound {M : Weight k k} (hM : M.PosDef)
    {B : ℝ} (hB : 0 ≤ B) (hSq : pairing M M ≤ B) :
    (M⁻¹ - (B + 1)⁻¹ • (1 : Weight k k)).PosSemidef := by
  let R := B + 1
  let e := hM.isHermitian.eigenvalues
  let U : Weight k k := hM.isHermitian.eigenvectorUnitary
  let E := Matrix.diagonal e
  let L := Matrix.diagonal fun i => (e i)⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hU' : U * star U = 1 := unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hCancel (X : Weight k k) : star U * (U * X) = X := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hSpec : M = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E, e] using hM.isHermitian.spectral_theorem
  have hSquare : M * M = U * (E * E) * star U := by
    calc
      _ = (U * E * star U) * (U * E * star U) := congrArg₂ (· * ·) hSpec hSpec
      _ = _ := by simp only [Matrix.mul_assoc, hCancel]
  have hTrace : pairing M M = ∑ i, e i ^ 2 := by
    have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
    rw [pairing, hMs, hSquare, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    simp only [E, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  have he (i : Fin k) : 0 < e i := hM.eigenvalues_pos i
  have hle (i : Fin k) : e i ≤ R := by
    have hi : e i ^ 2 ≤ ∑ j, e j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
    rw [hTrace] at hSq
    dsimp only [R]
    nlinarith only [hi, hSq, sq_nonneg (e i - 1 / 2)]
  have hEL : E * L = 1 := by
    dsimp only [E, L]
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i => e i * (e i)⁻¹) = (1 : Fin k → ℝ) from funext (fun i => mul_inv_cancel₀ (he i).ne')]
    exact Matrix.diagonal_one
  have hmul : M * (U * L * star U) = 1 := by
    calc
      _ = (U * E * star U) * (U * L * star U) := congrArg (fun X => X * (U * L * star U)) hSpec
      _ = U * (E * L) * star U := by simp only [Matrix.mul_assoc, hCancel]
      _ = 1 := by rw [hEL, Matrix.mul_one, hU']
  have hInv : U * L * star U = M⁻¹ := by
    have hm := congrArg (fun X : Weight k k => M⁻¹ * X) hmul
    change M⁻¹ * (M * (U * L * star U)) = M⁻¹ * 1 at hm
    rwa [Matrix.nonsing_inv_mul_cancel_left M _ hM.det_pos.ne'.isUnit, Matrix.mul_one] at hm
  have hdiag : (Matrix.diagonal fun i => (e i)⁻¹ - R⁻¹).PosSemidef := by
    exact Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ((inv_le_inv₀ hR (he i)).mpr (hle i))
  have hdiag' : Matrix.diagonal (fun i => (e i)⁻¹ - R⁻¹) = L - R⁻¹ • (1 : Weight k k) := by
    dsimp only [L]
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hc := hdiag.mul_mul_conjTranspose_same U
  rwa [hdiag', ← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU', hInv] at hc

private theorem pairing_mul_floor {c : ℝ} {K : Weight k k}
    (h : (K - c • (1 : Weight k k)).PosSemidef) (H : Weight k n) :
    c * pairing H H ≤ pairing H (K * H) := by
  have hP := trace_psd_nonneg (h.conjTranspose_mul_mul_same H)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, pairing, Matrix.mul_assoc] using hP

private theorem filter_pairing_lower (q R : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    let L := pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A
    filterPotential q A G - L ≤ pairing (filterGradient q A G) G - R * pairing G G := by
  let B := filterResidual q A G
  let T := q • A
  let S := Gᵀ * G
  have hh : pairing (filterGradient q A G) G = pairing B S := by
    simp only [filterGradient, pairing, Matrix.transpose_mul, Matrix.mul_assoc, B,
      (filterResidual_symm q hA G).eq, S]
  have hBS : 2 * pairing B S = pairing B B + pairing S S - pairing T T := by
    change 2 * pairing (S - T) S = pairing (S - T) (S - T) + pairing S S - pairing T T
    rw [pairing_sub_left, pairing_self_sub, pairing_comm T S]
    ring
  have hm : pairing G G = Matrix.trace B + q * Matrix.trace A := by
    simp only [pairing, B, filterResidual, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]
  have hBI := pairing_nonneg (B - (2 * R) • (1 : Weight n n))
  rw [pairing_self_sub, pairing_smul, pairing_one, pairing_smul_left, pairing_smul, pairing_identity] at hBI
  have hphi := four_filterPotential q hA G
  change 4 * filterPotential q A G = pairing B B at hphi
  dsimp only
  change filterPotential q A G - (pairing T T / 2 + R ^ 2 * ↑n + R * q * Matrix.trace A) ≤ _
  rw [hh, hm]
  nlinarith only [hBS, hBI, hphi, pairing_nonneg S]

private theorem filter_potential_coercive (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    pairing G G ≤ 2 * filterPotential q A G + (n : ℝ) / 2 + q * Matrix.trace A := by
  let B := filterResidual q A G
  have hI := pairing_nonneg (B - (1 : Weight n n))
  rw [pairing_self_sub, pairing_one, pairing_identity] at hI
  have hm : pairing G G = Matrix.trace B + q * Matrix.trace A := by
    simp only [pairing, B, filterResidual, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]
  have hphi : 4 * filterPotential q A G = pairing B B := four_filterPotential q hA G
  linarith only [hI, hm, hphi]

private theorem hasDerivAt_positive_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun y hy => by simp only [max_eq_left hy.le, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  · have heq (y : ℝ) : y⁻¹ * (max 0 y) ^ 2 = max 0 y := by
      rcases le_or_gt y 0 with hy | hy
      · simp only [max_eq_left hy, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · rw [max_eq_right hy.le, pow_two, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, max_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, smul_eq_mul, heq]
    have hc : Continuous (fun y : ℝ => max 0 y) := continuous_const.max continuous_id
    simpa only [max_self] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · rw [max_eq_right hx.le]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using (hasDerivAt_id x).pow 2
    exact hd.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => by
      change (max 0 y) ^ 2 = y ^ 2
      rw [max_eq_right hy.le])

private theorem upper_of_rate_nonpos_above {E J : ℝ → ℝ} {L : ℝ}
    (hE : ∀ u, 1 ≤ u → HasDerivWithinAt E (J u) (Ici 1) u)
    (hJ : ∀ u, 1 ≤ u → L < E u → J u ≤ 0) {u : ℝ} (hu : 1 ≤ u) :
    E u ≤ max L (E 1) := by
  let P := fun t => (max 0 (E t - L)) ^ 2
  let Jp := fun t => 2 * max 0 (E t - L) * J t
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivWithinAt P (Jp t) (Ici 1) t := by
    have hd := (hasDerivAt_positive_square (E t - L)).comp_hasDerivWithinAt t ((hE t ht).sub_const L)
    exact hd
  have hn (t : ℝ) (ht : 1 ≤ t) : Jp t ≤ 0 := by
    by_cases hL : L < E t
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (le_max_left _ _)) (hJ t ht hL)
    · simp only [Jp, max_eq_left (sub_nonpos.mpr (le_of_not_gt hL)), mul_zero, zero_mul, le_refl]
  have ha : AntitoneOn P (Ici 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))
  have hp := ha (show (1 : ℝ) ∈ Ici 1 from left_mem_Ici) hu hu
  have hmax : max 0 (E u - L) ≤ max 0 (E 1 - L) :=
    (sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).mp hp
  have hm : E u - L ≤ max 0 (E 1 - L) := (le_max_right _ _).trans hmax
  rcases le_or_gt (E 1) L with hL | hL
  · rw [max_eq_left hL]
    rw [max_eq_left (sub_nonpos.mpr hL)] at hm
    linarith only [hm]
  · rw [max_eq_right hL.le]
    rw [max_eq_right (sub_nonneg.mpr hL.le)] at hm
    linarith only [hm]

private theorem rate_nonpos_above {q R μ : ℝ} {A : Weight n n} (hA : A.IsSymm)
    (hq : 0 ≤ q) (hR : 0 < R) (hμ : 0 ≤ μ) (G : Weight k n) {K : Weight k k}
    (hK : (K - (μ / R) • (1 : Weight k k)).PosSemidef)
    (hE : pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A ≤ filterPotential q A G) :
    let H := filterGradient q A G
    (-pairing H (K * H) + ((1 - q) * μ) * pairing H G ≤ 0) := by
  let H := filterGradient q A G
  have hp : R * pairing G G ≤ pairing H G := by
    have hv := filter_pairing_lower q R hA G
    change filterPotential q A G - _ ≤ pairing H G - R * pairing G G at hv
    linarith only [hE, hv]
  have hHG : 0 ≤ pairing H G := (mul_nonneg hR.le (pairing_nonneg G)).trans hp
  have hYoung := pairing_nonneg (H - R • G)
  rw [pairing_self_sub, pairing_smul, pairing_smul_left, pairing_smul] at hYoung
  have hD : R * pairing H G ≤ pairing H H := by
    nlinarith only [hYoung, mul_le_mul_of_nonneg_left hp hR.le]
  have hfloor := (mul_le_mul_of_nonneg_left hD (div_nonneg hμ hR.le)).trans (pairing_mul_floor hK H)
  have hc : (μ / R) * (R * pairing H G) = μ * pairing H G := by
    field_simp
    ring
  rw [hc] at hfloor
  have hCoeff : (1 - q) * μ ≤ μ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith only [hq]) hμ
  have hd := mul_le_mul_of_nonneg_right hCoeff hHG
  dsimp only
  change -pairing H (K * H) + ((1 - q) * μ) * pairing H G ≤ 0
  linarith only [hfloor, hd]

/-- The covariance-weighted filters have a time-uniform squared Frobenius bound. -/
theorem IsSolution.uniform_weightedFilters_sq_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A C : Weight n n} (hA : A.PosSemidef) (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, 1 ≤ u → ∑ i, ∑ j, weightedFilters τ C W M u i j ^ 2 ≤ B := by
  obtain ⟨B, hB, hMbound⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  let R := B + 1
  let q := 2 * τ
  let G := weightedFilters τ C W M
  let K := scaledInverse τ M
  let E := fun u => filterPotential q A (G u)
  let L := pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A
  let H := fun u => filterGradient q A (G u)
  let J := fun u => -pairing (H u) (K u * H u) + ((1 - q) * u⁻¹) * pairing (H u) (G u)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hd (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt E (J u) (Ici 1) u :=
    h.hasDerivWithinAt_filter_potential hτ hAs hC hCs hu
  have hJ (u : ℝ) (hu : 1 ≤ u) (he : L < E u) : J u ≤ 0 := by
    let t := originalTime τ u
    have ht : 0 ≤ t := mul_nonneg hτ.le (Real.log_nonneg hu)
    have hInv : 0 ≤ u⁻¹ := inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans hu)
    have hM : pairing (M t) (M t) ≤ B := by
      rw [pairing_self]
      exact (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hMbound t ht)
    have hLow := psd_smul (inverse_floor_of_frobenius_bound (h t ht).1 hB hM) hInv
    have hFloor : (K u - (u⁻¹ / R) • (1 : Weight k k)).PosSemidef := by
      simpa only [smul_sub, smul_smul, div_eq_mul_inv, R, K, scaledInverse, t] using hLow
    exact rate_nonpos_above hAs hq hR hInv (G u) hFloor he.le
  let U := 2 * max L (E 1) + (n : ℝ) / 2 + q * Matrix.trace A
  refine ⟨|U|, abs_nonneg _, fun u hu => ?_⟩
  have he := upper_of_rate_nonpos_above hd hJ hu
  rw [← pairing_self]
  change pairing (G u) (G u) ≤ |U|
  apply le_trans _ (le_abs_self U)
  have hh := filter_potential_coercive q hAs (G u)
  change pairing (G u) (G u) ≤ 2 * E u + (n : ℝ) / 2 + q * Matrix.trace A at hh
  dsimp only [U]
  linarith only [hh, he]

private theorem entry_sq_le_sum {a b : ℕ} (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 := by
  have h : X i j ^ 2 ≤ ∑ m, X i m ^ 2 := Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)
  apply h.trans
  exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m)) (Finset.mem_univ i)

private def matrixBox {a b : ℕ} (L U : Weight a b) : Set (Weight a b) :=
  {X | ∀ i j, X i j ∈ Icc (L i j) (U i j)}

private theorem isCompact_matrixBox {a b : ℕ} (L U : Weight a b) : IsCompact (matrixBox L U) := by
  have h : matrixBox L U = univ.pi (fun i => univ.pi (fun j => Icc (L i j) (U i j))) := by
    ext X
    change (∀ i j, X i j ∈ Icc (L i j) (U i j)) ↔
      (∀ i ∈ (univ : Set (Fin a)), ∀ j ∈ (univ : Set (Fin b)), X i j ∈ Icc (L i j) (U i j))
    simp only [mem_univ, true_implies]
  rw [h]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc

private def scaledProductRate (q : ℝ) (A : Weight n n) (K : Weight k k) (G : Weight k n) (μ : ℝ) : ℝ :=
  let dK := -(K * G * Gᵀ * K)
  let dG := K * G * (q • A - Gᵀ * G) + ((1 - q) * μ) • G
  2 * pairing (K * G) (dK * G + K * dG)

private theorem eventual_scaledProductRate_bound {q : ℝ} {A : Weight n n} {K : ℝ → Weight k k}
    {G : ℝ → Weight k n} {Klimit : Weight k k} (hK : Tendsto K atTop (𝓝 Klimit))
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ u, 1 ≤ u → ∑ i, ∑ j, G u i j ^ 2 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ u in atTop, |scaledProductRate q A (K u) (G u) u⁻¹| ≤ L := by
  let S := matrixBox (fun i j => Klimit i j - 1) (fun i j => Klimit i j + 1)
  let T := matrixBox (fun _ _ => -(B + 1)) (fun _ _ => B + 1) (a := k) (b := n)
  let X := (S ×ˢ T) ×ˢ Icc (0 : ℝ) 1
  let f := fun x : (Weight k k × Weight k n) × ℝ => |scaledProductRate q A x.1.1 x.1.2 x.2|
  have hk : ∀ᶠ u in atTop, K u ∈ S := by
    change ∀ᶠ u in atTop, ∀ i j, K u i j ∈ Icc (Klimit i j - 1) (Klimit i j + 1)
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hK) i)) j).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  have hg (u : ℝ) (hu : 1 ≤ u) : G u ∈ T := by
    intro i j
    have hsq := (entry_sq_le_sum (G u) i j).trans (hG u hu)
    apply abs_le.mp
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsq, hB, sq_nonneg B]
  have hall : ∀ᶠ u in atTop, ((K u, G u), u⁻¹) ∈ X := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hk] with u hu hk
    exact ⟨⟨hk, hg u hu⟩, ⟨inv_nonneg.mpr (zero_le_one.trans hu), inv_le_one_of_one_le₀ hu⟩⟩
  have hcompact : IsCompact X :=
    ((isCompact_matrixBox _ _).prod (isCompact_matrixBox _ _)).prod isCompact_Icc
  have hnonempty : X.Nonempty := by
    obtain ⟨u, hu⟩ := hall.exists
    exact ⟨_, hu⟩
  have hf : Continuous f := by
    dsimp only [f, scaledProductRate, pairing]
    fun_prop
  obtain ⟨x, _, hx⟩ := hcompact.exists_isMaxOn hnonempty hf.continuousOn
  refine ⟨f x + 1, by dsimp only [f]; positivity, ?_⟩
  exact hall.mono fun u hu => ((isMaxOn_iff.mp hx) _ hu).trans (le_add_of_nonneg_right zero_le_one)

private theorem hasDerivWithinAt_pairing_self {a b : ℕ} {X : ℝ → Weight a b} {J : Weight a b}
    {s : Set ℝ} {u : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun t => X t i j) (J i j) s u) :
    HasDerivWithinAt (fun t => pairing (X t) (X t)) (2 * pairing (X u) J) s u := by
  have hTrace : HasDerivWithinAt (fun t => pairing (X t) (X t))
      (Matrix.trace (Jᵀ * X u + (X u)ᵀ * J)) s u :=
    HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
      hasDerivWithinAt_matrix_mul_apply (X := fun t => (X t)ᵀ) (X' := Jᵀ) (fun a b => hd b a) hd i i
  convert hTrace using 1
  rw [Matrix.trace_add, ← pairing, ← pairing, pairing_comm J (X u)]
  ring

private theorem tendsto_nonneg_dissipation {f J E : ℝ → ℝ} {Elimit : ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivWithinAt f (J t) (Ici 1) t)
    (hf_nonneg : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hE : ∀ t, 1 ≤ t → HasDerivWithinAt E (-f t) (Ici 1) t)
    (hElimit : Tendsto E atTop (𝓝 Elimit))
    (hBound : ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in atTop, |J t| ≤ L) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL, hbound⟩ := hBound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * L)
  let d := (ε / 2) * δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hLδ : L * δ = ε / 2 := by dsimp only [δ]; field_simp; ring
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hElimit (d / 4) (by positivity)
  refine ⟨max 1 (max T S), fun u hu => ?_⟩
  have hu₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have huT : T ≤ u := (le_max_left T S).trans ((le_max_right _ _).trans hu)
  have huS : S ≤ u := (le_max_right T S).trans ((le_max_right _ _).trans hu)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg u hu₁)]
  by_contra! hfBad
  have hset : Icc u (u + δ) ⊆ Ici (1 : ℝ) := fun x hx => hu₁.trans hx.1
  have hlow (x : ℝ) (hx : x ∈ Icc u (u + δ)) : ε / 2 ≤ f x := by
    have habs := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hf t (hset ht)).mono hset)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hT t (huT.trans ht.1)) x hx
    rw [Real.norm_eq_abs] at habs
    have hdiff : x - u ≤ δ := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hx.2)
    have hup := (mul_le_mul_of_nonneg_left hdiff hL.le).trans_eq hLδ
    have hab := (abs_le.mp (habs.trans hup)).1
    linarith only [hab, hfBad]
  let P := fun t => E t + (ε / 2) * t
  have hP (x : ℝ) (hx : x ∈ Icc u (u + δ)) :
      HasDerivWithinAt P (-f x + ε / 2) (Icc u (u + δ)) x := by
    simpa only [mul_one] using ((hE x (hset hx)).mono hset).add
      (((hasDerivAt_id x).const_mul (ε / 2)).hasDerivWithinAt)
  have hp : AntitoneOn P (Icc u (u + δ)) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x hx => (hP x hx).continuousWithinAt)
    (fun x hx => (hP x (interior_subset hx)).mono interior_subset)
    (fun x hx => by linarith only [hlow x (interior_subset hx)])
  have huv : u ≤ u + δ := le_add_of_nonneg_right hδ.le
  have hdiff := hp (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hgap : d ≤ E u - E (u + δ) := by
    change E (u + δ) + ε / 2 * (u + δ) ≤ E u + ε / 2 * u at hdiff
    dsimp only [d]
    linarith only [hdiff]
  have hnear := hS u huS
  have hnear' := hS (u + δ) (huS.trans huv)
  rw [Real.dist_eq, abs_lt] at hnear hnear'
  linarith only [hgap, hnear.2, hnear'.1, hd]

/-- The product of the scaled inverse and the covariance-weighted filters tends to zero. -/
theorem IsSolution.scaledInverse_mul_weightedFilters_tendsto_zero {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    Tendsto (fun u => scaledInverse τ M u * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let K := scaledInverse τ M
  let G := weightedFilters τ C W M
  let f := fun u => pairing (K u * G u) (K u * G u)
  let E := fun u => Matrix.trace (K u)
  let J := fun u => scaledProductRate (2 * τ) A (K u) (G u) u⁻¹
  obtain ⟨Klimit, _, hK, _⟩ := h.scaledInverse_tendsto hτ hA
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hE : Tendsto E atTop (𝓝 (Matrix.trace Klimit)) :=
    (continuous_id.matrix_trace.tendsto Klimit).comp hK
  have hf (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt f (J u) (Ici 1) u := by
    obtain ⟨hK', hG'⟩ := h.hasDerivWithinAt_compactification hτ hC hCs hu
    exact hasDerivWithinAt_pairing_self (hasDerivWithinAt_matrix_mul_apply hK' hG')
  have he (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt E (-f u) (Ici 1) u := by
    simpa only [f, pairing_self] using h.hasDerivWithinAt_trace_scaledInverse hτ hC hCs hu
  have hJ : ∃ L : ℝ, 0 < L ∧ ∀ᶠ u in atTop, |J u| ≤ L := eventual_scaledProductRate_bound hK hB hG
  have hf_lim := tendsto_nonneg_dissipation hf (fun u _ => pairing_nonneg (K u * G u)) he hE hJ
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu⟩ := Metric.tendsto_atTop.1 hf_lim (ε ^ 2) (by positivity)
  refine ⟨u, fun t ht => ?_⟩
  change dist ((K t * G t) i j) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have hf_small := hu t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pairing_nonneg (K t * G t))] at hf_small
  have hentry := entry_sq_le_sum (K t * G t) i j
  rw [← pairing_self] at hentry
  exact abs_lt_of_sq_lt_sq (hentry.trans_lt hf_small) hε.le

end HebbianPCA
