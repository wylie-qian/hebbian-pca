import HebbianPCA.Defect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.StarOrdered

/-! Matrix comparisons for the forced defect along every solution on the positive time axis. -/

open Set
open scoped Matrix BigOperators

namespace HebbianPCA

variable {k n : ℕ}

private theorem deriv_quadratic {D : ℝ → Weight k k} {L : Weight k k} {t : ℝ}
    (v : Fin k → ℝ)
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (L i j) (Ici 0) t) :
    HasDerivWithinAt (fun u => dotProduct (star v) (D u *ᵥ v))
      (dotProduct (star v) (L *ᵥ v)) (Ici 0) t := by
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (h i j).mul_const (v j)).const_mul (star v i)

/-- Integrating a positive semidefinite forcing in each fixed quadratic direction gives a
Loewner comparison between any two nonnegative times. -/
private theorem weighted_comparison {D Q : ℝ → Weight k k} {rate coeff : ℝ}
    (hcoeff : 0 ≤ coeff) (hSym : ∀ t, 0 ≤ t → (D t).IsSymm)
    (hQ : ∀ t, 0 ≤ t → (Q t).PosSemidef)
    (hD : ∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun u => D u i j)
      (((-rate) • D t + coeff • Q t) i j) (Ici 0) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (rate * t) • D t - Real.exp (rate * s) • D s).PosSemidef := by
  constructor
  · change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, (hSym s hs).eq, (hSym t (hs.trans hst)).eq]
  · intro v
    let f := fun x : ℝ => Real.exp (rate * x) * dotProduct (star v) (D x *ᵥ v)
    let df := fun x : ℝ => (Real.exp (rate * x) * coeff) * dotProduct (star v) (Q x *ᵥ v)
    have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt f (df x) (Ici 0) x := by
      have he : HasDerivAt (fun u : ℝ => Real.exp (rate * u)) (Real.exp (rate * x) * rate) x := by
        simpa using ((hasDerivAt_id x).const_mul rate).exp
      have h := he.hasDerivWithinAt.mul (deriv_quadratic v (hD x hx))
      convert h using 1
      dsimp only [df]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      ring
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun x hx => (hd x hx).continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
        (fun x hx => mul_nonneg (mul_nonneg (Real.exp_pos _).le hcoeff)
          ((hQ x (interior_subset hx)).2 v))
    simpa only [f, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hmono hs (hs.trans hst) hst

private theorem defect_symm (τ : ℝ) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    (defect τ W M).IsSymm := by
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  simp only [Matrix.IsSymm, defect, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hMs]

/-- The first integrating factor uses the forcing `4(1−2τ)M²`. -/
theorem IsSolution.defect_exp_four_comparison {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (4 * t) • defect τ (W t) (M t) -
      Real.exp (4 * s) • defect τ (W s) (M s)).PosSemidef := by
  apply weighted_comparison (D := fun x => defect τ (W x) (M x)) (Q := fun x => M x * M x)
    (coeff := 4 * (1 - 2 * τ)) (by linarith)
    (fun x hx => defect_symm τ (W x) (h x hx).1) _ _ hs hst
  · intro x hx
    have hMs : (M x)ᴴ = M x := (h x hx).1.isHermitian.eq
    simpa only [hMs] using Matrix.posSemidef_self_mul_conjTranspose (M x)
  · exact fun x hx => h.hasDerivWithinAt_defect hτ.ne' hA hx

/-- The faster integrating factor uses the forcing `(2/τ)(1−2τ)WWᵀ`. -/
theorem IsSolution.defect_exp_two_div_comparison {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (2 / τ * t) • defect τ (W t) (M t) -
      Real.exp (2 / τ * s) • defect τ (W s) (M s)).PosSemidef := by
  have hnonneg : 0 ≤ 2 / τ * (1 - 2 * τ) :=
    mul_nonneg (div_nonneg (by norm_num) hτ.le) (by linarith)
  apply weighted_comparison (D := fun x => defect τ (W x) (M x)) (Q := fun x => W x * (W x)ᵀ)
    hnonneg (fun x hx => defect_symm τ (W x) (h x hx).1) _ _ hs hst
  · intro x _
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (W x)
  · intro x hx i j
    have hrearrange :
        (-(2 / τ)) • defect τ (W x) (M x) + (2 / τ * (1 - 2 * τ)) • (W x * (W x)ᵀ) =
        (-4 : ℝ) • defect τ (W x) (M x) + (4 * (1 - 2 * τ)) • (M x * M x) := by
      ext i j
      simp only [defect, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      field_simp [hτ.ne']
      ring
    rw [hrearrange]
    exact h.hasDerivWithinAt_defect hτ.ne' hA hx i j

private theorem psd_scale {P : Weight k k} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef := by
  constructor
  · have hs : Pᵀ = P := by simpa using hP.isHermitian.eq
    change _ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hs]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hP.2 v)

/-- For every admissible trajectory a negative initial defect is bounded below by its
initial value times `exp (−2t/τ)`, with no rank condition on the feedforward weights. -/
theorem IsSolution.defect_lower_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    (defect τ (W t) (M t) - Real.exp (-(2 / τ * t)) • defect τ (W 0) (M 0)).PosSemidef := by
  have he := h.defect_exp_two_div_comparison hτ hhalf hA (s := 0) (le_refl _) ht
  rw [mul_zero, Real.exp_zero, one_smul] at he
  have hd := psd_scale he (Real.exp_pos (-(2 / τ * t))).le
  rwa [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hd

private theorem covariance_lower_of_defect_comparison {τ a : ℝ} (ha : 0 ≤ a)
    {A : Weight n n} (haA : (A - a • 1).PosSemidef) (W : Weight k n)
    {M E : Weight k k} (hM : M.PosDef) (hD : (defect τ W M - E).PosSemidef) :
    (M⁻¹ * W * A * Wᵀ * M⁻¹ - (2 * τ * a) • (1 : Weight k k) -
      a • (M⁻¹ * E * M⁻¹)).PosSemidef := by
  let F := M⁻¹ * W
  have hMinv : M⁻¹ᴴ = M⁻¹ := hM.inv.isHermitian.eq
  have hWt : Wᴴ = Wᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
  have hFt : Fᴴ = Wᵀ * M⁻¹ := by
    change (M⁻¹ * W)ᴴ = _
    rw [Matrix.conjTranspose_mul, hWt, hMinv]
  have hCov := haA.mul_mul_conjTranspose_same F
  rw [hFt] at hCov
  have hGram := hD.mul_mul_conjTranspose_same M⁻¹
  rw [hMinv] at hGram
  have hdet := hM.det_pos.ne'.isUnit
  have hId : M⁻¹ * (M * M) * M⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_mul_cancel_left M M hdet, Matrix.mul_nonsing_inv M hdet]
  have hexpand : M⁻¹ * defect τ W M * M⁻¹ = F * (Wᵀ * M⁻¹) - (2 * τ) • 1 := by
    simp only [defect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hId]
    simp only [F, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hexpand] at hGram
  have hsum := hCov.add (psd_scale hGram ha)
  have heq : F * (A - a • 1) * (Wᵀ * M⁻¹) +
      a • (F * (Wᵀ * M⁻¹) - (2 * τ) • 1 - M⁻¹ * E * M⁻¹) =
      M⁻¹ * W * A * Wᵀ * M⁻¹ - (2 * τ * a) • 1 - a • (M⁻¹ * E * M⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub, smul_smul, F, Matrix.mul_assoc]
    module
  rwa [heq] at hsum

/-- The lateral ODE is bounded below by `2τa I` with an explicit correction involving the
initial defect. This comparison allows indefinite initial defects. -/
theorem IsSolution.lateral_rhs_lower_bound {τ a : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (ha : 0 ≤ a) {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    (τ • rhsM τ A (W t) (M t) + M t - (2 * τ * a) • 1 -
      a • ((M t)⁻¹ * (Real.exp (-(2 / τ * t)) • defect τ (W 0) (M 0)) * (M t)⁻¹)).PosSemidef := by
  simpa only [rhsM, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, sub_add_cancel] using
    covariance_lower_of_defect_comparison ha haA (W t) (h t ht).1
      (h.defect_lower_bound hτ hhalf hA ht)

/-- A positive initial defect gives a time-uniform lower barrier for the lateral matrix:
`M(t) ≥ exp(−t/τ) M(0) + (1−exp(−t/τ)) (2τa)I` for `A ≥ aI`. -/
theorem IsSolution.lateral_lower_of_initial_defect {τ a : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (ha : 0 ≤ a) {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (hD₀ : (defect τ (W 0) (M 0)).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (M t - (Real.exp (-(τ⁻¹ * t)) • M 0 +
      ((1 - Real.exp (-(τ⁻¹ * t))) * (2 * τ * a)) • (1 : Weight k k))).PosSemidef := by
  let floor := (2 * τ * a) • (1 : Weight k k)
  let cov := fun s => (M s)⁻¹ * W s * A * (W s)ᵀ * (M s)⁻¹
  have hCov (s : ℝ) (hs : 0 ≤ s) : (cov s - floor).PosSemidef := by
    have hd := (h.defect_lower_bound hτ hhalf hA hs).add
      (psd_scale hD₀ (Real.exp_pos (-(2 / τ * s))).le)
    rw [sub_add_cancel] at hd
    simpa only [cov, floor, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero] using
      covariance_lower_of_defect_comparison ha haA (W s) (E := 0) (h s hs).1
        (by simpa only [sub_zero] using hd)
  have hSym (s : ℝ) (hs : 0 ≤ s) : (M s - floor).IsSymm := by
    have hMs : (M s)ᵀ = M s := by simpa using (h s hs).1.isHermitian.eq
    simp only [Matrix.IsSymm, Matrix.transpose_sub, hMs, floor, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hRate (s : ℝ) (hs : 0 ≤ s) (i j : Fin k) :
      HasDerivWithinAt (fun u => (M u - floor) i j)
        (((-τ⁻¹) • (M s - floor) + τ⁻¹ • (cov s - floor)) i j) (Ici 0) s := by
    have heq : (-τ⁻¹) • (M s - floor) + τ⁻¹ • (cov s - floor) = rhsM τ A (W s) (M s) := by
      change _ = τ⁻¹ • (cov s - M s)
      module
    rw [heq]
    exact ((h s hs).2.2 i j).sub_const (floor i j)
  have hp := weighted_comparison (D := fun s => M s - floor) (Q := fun s => cov s - floor)
    (inv_nonneg.mpr hτ.le) hSym hCov hRate (s := 0) (le_refl _) ht
  rw [mul_zero, Real.exp_zero, one_smul] at hp
  have hscaled := psd_scale hp (Real.exp_pos (-(τ⁻¹ * t))).le
  rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hscaled
  have heq : M t - floor - Real.exp (-(τ⁻¹ * t)) • (M 0 - floor) =
      M t - (Real.exp (-(τ⁻¹ * t)) • M 0 + ((1 - Real.exp (-(τ⁻¹ * t))) * (2 * τ * a)) • 1) := by
    dsimp only [floor]
    module
  rwa [heq] at hscaled

end HebbianPCA
