import HebbianPCA.FlowLinearization
import HebbianPCA.WellPosed

/-! Expanding directions at interior equilibria outside the principal subspace. -/

open Filter Set
open scoped Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

private theorem equilibrium_filter_identities {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    {W : Weight k n} {M : Weight k k} (heq : IsEquilibrium τ A (W, M)) :
    filters W M * A = M * filters W M ∧ filters W M * (filters W M)ᵀ = 1 := by
  let F := filters W M
  have hM := heq.1
  have hdet := hM.det_pos.ne'.isUnit
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hdet
  have hFA : F * A = W := sub_eq_zero.mp ((smul_eq_zero.mp heq.2.1).resolve_left (by norm_num))
  have hInv : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hCov : M⁻¹ * W * A * Wᵀ * M⁻¹ = F * A * Fᵀ := by
    simp only [F, filters, Matrix.transpose_mul, hInv, Matrix.mul_assoc]
  have hMforce : F * A * Fᵀ = M := by
    rw [← hCov]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq.2.2).resolve_left (inv_ne_zero hτ.ne'))
  have hInvariant : F * A = M * F := hFA.trans hMF.symm
  have hGram : M * (F * Fᵀ) = M * 1 := by
    rw [← Matrix.mul_assoc, ← hInvariant, hMforce, Matrix.mul_one]
  rw [← Matrix.nonsing_inv_mul_cancel_left M (F * Fᵀ) hdet, hGram,
    Matrix.nonsing_inv_mul_cancel_left M _ hdet]
  exact ⟨hInvariant, rfl⟩

/-- At an orthonormal invariant frame that misses the cutoff subspace, some selected
eigenvalue lies at or below the cutoff and some omitted eigenvector lies above it. -/
theorem exists_eigenvalue_crossing_of_nonprincipal_frame {A : Weight n n} (hA : A.IsSymm)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k) {M : Weight k k}
    (hM : M.PosDef) {F : Weight k n} (hFA : F * A = M * F) (hGram : F * Fᵀ = 1)
    (hwrong : Submodule.span ℝ (range fun i => F i) ≠ topSpace A c) :
    ∃ (w : Fin k → ℝ) (v : Fin n → ℝ) (σ ρ : ℝ),
      w ≠ 0 ∧ v ≠ 0 ∧ 0 < σ ∧ σ ≤ c ∧ c < ρ ∧
      M *ᵥ w = σ • w ∧ A *ᵥ v = ρ • v ∧ F *ᵥ v = 0 := by
  let L := Matrix.toLin' Fᵀ
  let S := LinearMap.range L
  have hS : S = Submodule.span ℝ (range fun i => F i) := by
    change LinearMap.range (Matrix.mulVecLin Fᵀ) = _
    rw [Matrix.range_mulVecLin]
    rfl
  have hFright (u : Fin k → ℝ) : F *ᵥ (Fᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hGram, Matrix.one_mulVec]
  have hInj : Function.Injective L :=
    (show Function.LeftInverse (fun v => F *ᵥ v) L from hFright).injective
  have hSdim : Module.finrank ℝ S = k := by
    rw [← (LinearEquiv.ofInjective L hInj).finrank_eq, Module.finrank_fin_fun]
  have hST : S ≠ topSpace A c := by simpa only [hS] using hwrong
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hAF : A * Fᵀ = Fᵀ * M := by
    simpa only [Matrix.transpose_mul, hA.eq, hMs] using congrArg Matrix.transpose hFA
  have hLift {u : Fin k → ℝ} {σ : ℝ} (hu : M *ᵥ u = σ • u) :
      A *ᵥ (Fᵀ *ᵥ u) = σ • (Fᵀ *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hAF, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  let e := hM.isHermitian.eigenvalues
  let b := hM.isHermitian.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))
  have he (i : Fin k) : M *ᵥ b i = e i • b i := hM.isHermitian.mulVec_eigenvectorBasis i
  have hLow : ∃ i, e i ≤ c := by
    by_contra hn
    have hHigh (i : Fin k) : c < e i := lt_of_not_ge fun hi => hn ⟨i, hi⟩
    apply hST
    apply Submodule.eq_of_le_of_finrank_le ?_ (by rw [hc, hSdim])
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ ((le_iSup
      (fun a : Ioi c => Module.End.eigenspace (Matrix.toLin' A) a.1) ⟨e i, hHigh i⟩)
        (Module.End.mem_eigenspace_iff.mpr (hLift (he i))))
  obtain ⟨i, hi⟩ := hLow
  have hTS : ¬topSpace A c ≤ S := fun h => hST
    (Submodule.eq_of_le_of_finrank_le h (by rw [hc, hSdim])).symm
  have hMissing : ∃ a : Ioi c, ∃ x : Fin n → ℝ,
      x ∈ Module.End.eigenspace (Matrix.toLin' A) a.1 ∧ x ∉ S := by
    by_contra hn
    apply hTS
    unfold topSpace
    exact iSup_le fun a x hx => not_not.mp (fun hxS => hn ⟨a, x, hx, hxS⟩)
  obtain ⟨a, x, hx, hxS⟩ := hMissing
  have hAx : A *ᵥ x = a.1 • x := Module.End.mem_eigenspace_iff.mp hx
  have hFx : M *ᵥ (F *ᵥ x) = a.1 • (F *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hFA, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul]
  let v := x - Fᵀ *ᵥ (F *ᵥ x)
  have hv : v ≠ 0 := by
    intro hz
    exact hxS ⟨F *ᵥ x, (sub_eq_zero.mp hz).symm⟩
  have hAv : A *ᵥ v = a.1 • v := by
    simp only [v, Matrix.mulVec_sub, hAx, hLift hFx, smul_sub]
  have hFv : F *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hFright, sub_self]
  exact ⟨b i, v, e i, a.1, hM.isHermitian.eigenvectorBasis.orthonormal.ne_zero i,
    hv, hM.eigenvalues_pos i, hi, a.2, he i, hAv, hFv⟩

private theorem exists_positive_weight_direction {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    {W : Weight k n} {M : Weight k k} (heq : IsEquilibrium τ A (W, M))
    (hwrong : (W, M) ∉ principalEquilibria τ A c) :
    ∃ (Δ : Weight k n) (η : ℝ) (Q : Weight k k), Δ ≠ 0 ∧ 0 < η ∧
      (∀ s : ℝ, rhsW A (W + s • Δ) M = s • (η • Δ)) ∧
      (∀ s : ℝ, rhsM τ A (W + s • Δ) M = (s * s) • Q) := by
  let F := filters W M
  have hM := heq.1
  have hdet := hM.det_pos.ne'.isUnit
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hdet
  obtain ⟨hFA, hGram⟩ := equilibrium_filter_identities hτ heq
  have hWrongSpan : Submodule.span ℝ (range fun i => F i) ≠ topSpace A c :=
    fun h => hwrong ⟨heq, hGram, h⟩
  obtain ⟨w, v, σ, ρ, hwn, hvn, hσ, hσc, hcρ, hMw, hAv, hFv⟩ :=
    exists_eigenvalue_crossing_of_nonprincipal_frame hA hc hM hFA hGram hWrongSpan
  let Δ := Matrix.vecMulVec w v
  let η := 2 * (ρ / σ - 1)
  have hη : 0 < η := by
    have hratio : 1 < ρ / σ := (lt_div_iff₀ hσ).mpr (by simpa using hσc.trans_lt hcρ)
    exact mul_pos (by norm_num) (sub_pos.mpr hratio)
  have hΔ : Δ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hwn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hvn
    intro hz
    exact mul_ne_zero hi hj (congrArg (fun X : Weight k n => X i j) hz)
  have hLeft : M * Δ = σ • Δ := by
    have hMul : M * Δ = Matrix.vecMulVec (M *ᵥ w) v := by
      ext i j
      simp only [Δ, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc]
    rw [hMul, hMw]
    ext i j
    simp only [Δ, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  have hInvΔ : M⁻¹ * Δ = σ⁻¹ • Δ := by
    have h := congrArg (fun X : Weight k n => M⁻¹ * X) hLeft
    change M⁻¹ * (M * Δ) = M⁻¹ * (σ • Δ) at h
    rw [Matrix.nonsing_inv_mul_cancel_left M Δ hdet, Matrix.mul_smul] at h
    calc
      M⁻¹ * Δ = σ⁻¹ • (σ • (M⁻¹ * Δ)) := by
        rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
      _ = σ⁻¹ • Δ := congrArg (σ⁻¹ • ·) h.symm
  have hMulRight {m : ℕ} (X : Weight n m) : Δ * X = Matrix.vecMulVec w (v ᵥ* X) := by
    ext i j
    simp only [Δ, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
      Finset.mul_sum, mul_assoc]
  have hRight : Δ * A = ρ • Δ := by
    have h : v ᵥ* A = ρ • v := by rw [← hA.eq, Matrix.vecMul_transpose, hAv]
    rw [hMulRight, h]
    ext i j
    simp only [Δ, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hLinear : M⁻¹ * Δ * A = (ρ / σ) • Δ := by
    rw [hInvΔ, Matrix.smul_mul, hRight, smul_smul, div_eq_mul_inv, mul_comm σ⁻¹ ρ]
  have hWv : W *ᵥ v = 0 := by
    rw [← hMF, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_zero]
  have hCross₁ : Δ * A * Wᵀ = 0 := by
    rw [hRight, Matrix.smul_mul, hMulRight, Matrix.vecMul_transpose, hWv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero,
      smul_zero, Matrix.zero_apply]
  have hCross₂ : W * A * Δᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.transpose_zero,
      Matrix.mul_assoc] using congrArg Matrix.transpose hCross₁
  have hCov (s : ℝ) : (W + s • Δ) * A * (W + s • Δ)ᵀ =
      W * A * Wᵀ + (s * s) • (Δ * A * Δᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hCross₁, hCross₂, smul_zero, zero_add, add_zero, smul_smul]
  have hWbase : M⁻¹ * W * A = W := hFA.trans hMF
  have hMbase : M⁻¹ * (W * A * Wᵀ) * M⁻¹ = M := by
    simpa only [Matrix.mul_assoc] using
      sub_eq_zero.mp ((smul_eq_zero.mp heq.2.2).resolve_left (inv_ne_zero hτ.ne'))
  refine ⟨Δ, η, τ⁻¹ • (M⁻¹ * (Δ * A * Δᵀ) * M⁻¹), hΔ, hη, ?_, ?_⟩
  · intro s
    rw [rhsW, filters, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      hWbase, hLinear]
    ext i j
    simp only [η, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · intro s
    rw [rhsM, Matrix.mul_assoc M⁻¹ (W + s • Δ) A,
      Matrix.mul_assoc M⁻¹ ((W + s • Δ) * A) ((W + s • Δ)ᵀ),
      hCov, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hMbase]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring

/-- The Jacobian in the independent matrix coordinates has a positive eigenvalue at
every interior equilibrium outside the principal subspace. -/
theorem exists_positive_eigendirection_of_nonprincipal_equilibrium {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    {p : InitialCoordinates k n} (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c) :
    ∃ (d : InitialCoordinates k n) (η : ℝ), d ≠ 0 ∧ 0 < η ∧
      fderiv ℝ (coordinateField τ A) p d = η • d := by
  obtain ⟨Δ, η, Q, hΔ, hη, hWpath, hMpath⟩ :=
    exists_positive_weight_direction hτ hA hc heq hwrong
  let d : InitialCoordinates k n := (fun i j => Δ i j, 0)
  let q : InitialCoordinates k n := (0, fun ij => Q ij.1.1 ij.1.2)
  have hd : d ≠ 0 := by
    intro hz
    apply hΔ
    ext i j
    exact congrArg (fun x : InitialCoordinates k n => x.1 i j) hz
  have hPath (s : ℝ) : coordinateField τ A (p + s • d) = s • (η • d) + (s * s) • q := by
    have hLat : symOf (p + s • d).2 = symOf p.2 := by simp [d]
    have hFeed : Matrix.of (p + s • d).1 = Matrix.of p.1 + s • Δ := rfl
    simp only [coordinateField, hFeed, hLat, hWpath, hMpath]
    apply Prod.ext
    · funext i j
      simp [d, q, Matrix.smul_apply]
    · funext ij
      simp [d, q, Matrix.smul_apply]
  have hAlong : HasDerivAt (fun s : ℝ => coordinateField τ A (p + s • d)) (η • d) 0 := by
    have hLinear := (hasDerivAt_id (0 : ℝ)).smul_const (η • d)
    have hSquare : HasDerivAt (fun s : ℝ => s * s) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    convert hLinear.add (hSquare.smul_const q) using 1
    · funext s
      exact hPath s
    · simp
  have hLine : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hDiff := (contDiffAt_coordinateField τ A p heq.1.det_pos.ne').hasStrictFDerivAt le_rfl
  have hDiff' : HasFDerivAt (coordinateField τ A) (fderiv ℝ (coordinateField τ A) p)
      (p + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hDiff.hasFDerivAt
  have hJac : HasDerivAt (fun s : ℝ => coordinateField τ A (p + s • d))
      (fderiv ℝ (coordinateField τ A) p d) 0 := by
    exact hDiff'.comp_hasDerivAt 0 hLine
  exact ⟨d, η, hd, hη, hJac.unique hAlong⟩

/-- The strict derivative of a positive time map of the original local flow has an
eigenvalue greater than one at a nonprincipal equilibrium. -/
theorem nonprincipal_equilibrium_timeMap_has_expanding_direction {τ T : ℝ} (hτ : 0 < τ)
    (hT : 0 < T) {A : Weight n n} (hA : A.IsSymm) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c)
    (X : InitialCoordinates k n → ℝ → InitialCoordinates k n) (h₀ : ∀ v, X v 0 = v)
    (hstat : ∀ t ∈ Icc 0 T, X p t = p)
    (hjoint : ∀ t ∈ Icc 0 T, ContinuousAt
      (fun x : InitialCoordinates k n × ℝ => X x.1 x.2) (p, t))
    (hsol : ∀ᶠ v in 𝓝 p, ContinuousOn (X v) (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (X v) (coordinateField τ A (X v t)) (Ici t) t) :
    ∃ (D : InitialCoordinates k n →L[ℝ] InitialCoordinates k n)
      (d : InitialCoordinates k n) (m : ℝ), HasStrictFDerivAt (fun v => X v T) D p ∧
        d ≠ 0 ∧ 1 < m ∧ D d = m • d := by
  obtain ⟨d, η, hd, hη, hEig⟩ :=
    exists_positive_eigendirection_of_nonprincipal_equilibrium hτ hA hc heq hwrong
  let D := fderiv ℝ (coordinateField τ A) p
  have hDiff : HasStrictFDerivAt (coordinateField τ A) D p :=
    (contDiffAt_coordinateField τ A p heq.1.det_pos.ne').hasStrictFDerivAt le_rfl
  exact ⟨NormedSpace.exp ℝ (T • D), d, Real.exp (T * η),
    timeMap_derivative_eq_exp hT.le hDiff X h₀ hstat hjoint hsol, hd,
    Real.one_lt_exp_iff.mpr (mul_pos hT hη), exp_apply_eigenvector D hEig T⟩

end HebbianPCA
