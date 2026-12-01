import HebbianPCA.InteriorBlocks
import HebbianPCA.BoundarySpectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Real feature coordinates and the expanding cone for the interior time map. -/

open Filter Set
open scoped Matrix Topology

namespace HebbianPCA

section DiagonalCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A separating family of real eigenfunctionals contains a dual basis and hence
gives a linear coordinate system in which the generator is diagonal. -/
theorem diagonal_coordinates_of_separating_eigenfunctionals {I : Type*} (D : E →L[ℝ] E)
    (l : I → E →ₗ[ℝ] ℝ) (a : I → ℝ) (hl : ∀ i v, l i (D v) = a i * l i v)
    (hsep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ m : ℕ, ∃ e : E ≃L[ℝ] (Fin m → ℝ), ∃ r : Fin m → ℝ,
      ∀ v i, e (D v) i = r i * e v i := by
  classical
  let S : Set (E →ₗ[ℝ] ℝ) := range l
  have hS : Submodule.span ℝ S = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! hn
    exact hv (hsep v fun i => hn (l i) ⟨i, rfl⟩)
  let hEmpty : LinearIndepOn ℝ id (∅ : Set (E →ₗ[ℝ] ℝ)) := linearIndepOn_empty ℝ id
  let hSub : (∅ : Set (E →ₗ[ℝ] ℝ)) ⊆ S := empty_subset S
  let hTop : ⊤ ≤ Submodule.span ℝ S := hS.ge
  let B := Basis.extendLe hEmpty hSub hTop
  let t := hEmpty.extend hSub
  letI : Fintype t := FiniteDimensional.fintypeBasisIndex B
  let m := Fintype.card t
  let ι : t ≃ Fin m := Fintype.equivFin t
  let b := B.reindex ι
  have hBasis (i : Fin m) : ∃ j, l j = b i := by
    have hMem : B (ι.symm i) ∈ S := Basis.extendLe_subset hEmpty hSub hTop ⟨_, rfl⟩
    simpa only [Basis.reindex_apply, b] using hMem
  choose j hj using hBasis
  let e := ((Module.evalEquiv ℝ E).trans b.dualBasis.equivFun).toContinuousLinearEquiv
  refine ⟨m, e, fun i => a (j i), fun v i => ?_⟩
  change b.dualBasis.equivFun (Module.evalEquiv ℝ E (D v)) i =
    a (j i) * b.dualBasis.equivFun (Module.evalEquiv ℝ E v) i
  simpa only [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply, ← hj i]
    using hl (j i) v

/-- Positive rates in real diagonal coordinates give a uniform expanding cone
for every positive time. The stable coordinate includes the zero rates. -/
theorem cone_of_real_diagonal_coordinates (D : E →L[ℝ] E) {m : ℕ}
    (e : E ≃L[ℝ] (Fin m → ℝ)) (r : Fin m → ℝ) (he : ∀ v i, e (D v) i = r i * e v i)
    (hr : ∃ i, 0 < r i) {T : ℝ} (hT : 0 < T) :
    ∃ (u : E ≃L[ℝ] (({i // r i ≤ 0} → ℝ) × ({i // ¬r i ≤ 0} → ℝ))) (b : ℝ),
      1 < b ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
        let w := u (NormedSpace.exp ℝ (T • D) (u.symm v))
        ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖ := by
  classical
  let I := {i // r i ≤ 0}
  let J := {i // ¬r i ≤ 0}
  let split : (Fin m → ℝ) ≃ₗ[ℝ] ((I → ℝ) × (J → ℝ)) :=
    { Equiv.piEquivPiSubtypeProd (fun i => r i ≤ 0) (fun _ => ℝ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let u := (e.toLinearEquiv.trans split).toContinuousLinearEquiv
  letI : Nonempty J := by obtain ⟨i, hi⟩ := hr; exact ⟨⟨i, not_le_of_gt hi⟩⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : J => r i)
    Finset.univ_nonempty
  let b := Real.exp (T * r j)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (mul_pos hT (lt_of_not_ge j.2))
  have hExp (v : E) (i : Fin m) : e (NormedSpace.exp ℝ (T • D) v) i =
      Real.exp (T * r i) * e v i := by
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
      e.toContinuousLinearMap
    exact eigenfunctional_exp_apply D L (r i) (fun x => he x i) v T
  refine ⟨u, b, hb, fun v hv => ?_⟩
  let w := u (NormedSpace.exp ℝ (T • D) (u.symm v))
  have hI (i : I) : w.1 i = Real.exp (T * r i) * v.1 i := by
    have h : e (u.symm v) i = v.1 i := by
      change (u (u.symm v)).1 i = v.1 i
      rw [u.apply_symm_apply]
    change e (NormedSpace.exp ℝ (T • D) (u.symm v)) i = _
    rw [hExp, h]
  have hJ (i : J) : w.2 i = Real.exp (T * r i) * v.2 i := by
    have h : e (u.symm v) i = v.2 i := by
      change (u (u.symm v)).2 i = v.2 i
      rw [u.apply_symm_apply]
    change e (NormedSpace.exp ℝ (T • D) (u.symm v)) i = _
    rw [hExp, h]
  change ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [hI, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hT.le i.2))).trans (norm_le_pi_norm v.1 i)).trans hv
  · rw [← norm_smul_of_nonneg (zero_le_one.trans hb.le) v.2]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    apply le_trans _ (norm_le_pi_norm w.2 i)
    rw [hJ]
    change ‖b * v.2 i‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hmin _ (Finset.mem_univ _)) hT.le)) (norm_nonneg _)

end DiagonalCone

variable {k n : ℕ}

private def matrixSandwich {a b c d : ℕ} (X : Weight a b) (Y : Weight c d) :
    Weight b c →ₗ[ℝ] Weight a d where
  toFun Z := X * Z * Y
  map_add' U V := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t U := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private def weightProjection (k n : ℕ) : InitialCoordinates k n →ₗ[ℝ] Weight k n where
  toFun x := Matrix.of x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lateralProjection (k n : ℕ) : InitialCoordinates k n →ₗ[ℝ] Weight k k where
  toFun x := symOf x.2
  map_add' x y := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
  map_smul' t x := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]

private def matrixEntryMap {a b : ℕ} (i : Fin a) (j : Fin b) : Weight a b →ₗ[ℝ] ℝ where
  toFun Z := Z i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orthogonal_diagonalizing_frame {m : ℕ} {B : Weight m m} (hB : B.IsHermitian) :
    ∃ Q : Weight m m, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * B * Q = Matrix.diagonal hB.eigenvalues := by
  let Q : Weight m m := hB.eigenvectorUnitary
  have hLeft : Qᵀ * Q = 1 := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hRight : Q * Qᵀ = 1 := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hSpec : B = Q * Matrix.diagonal hB.eigenvalues * Qᵀ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  refine ⟨Q, hLeft, hRight, ?_⟩
  calc
    _ = Qᵀ * (Q * Matrix.diagonal hB.eigenvalues * Qᵀ) * Q := by rw [← hSpec]
    _ = (Qᵀ * Q) * Matrix.diagonal hB.eigenvalues * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hLeft, Matrix.one_mul, Matrix.mul_one]

private theorem eigenbasis_coord_mulVec {m : ℕ} (B : Weight m m)
    (b : Basis (Fin m) ℝ (Fin m → ℝ)) (e : Fin m → ℝ)
    (he : ∀ i, B *ᵥ b i = e i • b i) (v : Fin m → ℝ) (i : Fin m) :
    b.coord i (B *ᵥ v) = e i * b.coord i v := by
  have h : (b.coord i).comp (Matrix.toLin' B) = e i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, he, map_smul, LinearMap.smul_apply]
    by_cases hij : j = i
    · rw [hij]
    · simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hij]
  exact DFunLike.congr_fun h v

private theorem matrix_eq_zero_of_orthogonal_sandwich {Q : Weight k k} {P : Weight n n}
    (hQ : Q * Qᵀ = 1) (hP : P * Pᵀ = 1) {Z : Weight k n}
    (hZ : Qᵀ * Z * P = 0) : Z = 0 := by
  calc
    Z = (Q * Qᵀ) * Z * (P * Pᵀ) := by rw [hQ, hP, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * Z * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]

/-- At every interior equilibrium in the stated timescale range the entire real
Jacobian is diagonalizable. The coordinates include the symmetric lateral variables. -/
theorem interior_jacobian_has_real_diagonal_coordinates {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2)) :
    ∃ m : ℕ, ∃ e : InitialCoordinates k n ≃L[ℝ] (Fin m → ℝ), ∃ r : Fin m → ℝ,
      ∀ v i, e (fderiv ℝ (coordinateField τ A) p v) i = r i * e v i := by
  classical
  let E := InitialCoordinates k n
  let J := fderiv ℝ (coordinateField τ A) p
  let M := symOf p.2
  let F := filters (Matrix.of p.1) M
  have hM : M.PosDef := heq.1
  have hAh : A.IsHermitian := by simpa using hA.eq
  let σ := hM.isHermitian.eigenvalues
  let ρ := hAh.eigenvalues
  have hσ (i : Fin k) : 0 < σ i := hM.eigenvalues_pos i
  obtain ⟨Q, hQl, hQr, hDiagM⟩ := orthogonal_diagonalizing_frame hM.isHermitian
  obtain ⟨P, _, hPr, hDiagA⟩ := orthogonal_diagonalizing_frame hAh
  let U : E →ₗ[ℝ] Weight k k := (matrixSandwich 1 Fᵀ).comp (weightProjection k n)
  let Y : E →ₗ[ℝ] Weight k k := lateralProjection k n
  let V : E →ₗ[ℝ] Weight k n := weightProjection k n - (matrixSandwich 1 F).comp U
  let Uc := (matrixSandwich Qᵀ Q).comp U
  let Yc := (matrixSandwich Qᵀ Q).comp Y
  let Vc := (matrixSandwich Qᵀ P).comp V
  have hUview (v : E) : U v = Matrix.of v.1 * Fᵀ := by
    simp only [U, LinearMap.comp_apply, matrixSandwich, weightProjection, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.one_mul]
  have hYview (v : E) : Y v = symOf v.2 := rfl
  have hVview (v : E) : V v = Matrix.of v.1 - U v * F := by
    simp only [V, LinearMap.sub_apply, LinearMap.comp_apply, matrixSandwich, weightProjection,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul]
  have hRates (v : E) :
      let L := M⁻¹ * (U v - Y v) * M
      U (J v) = (2 : ℝ) • (L - U v) ∧
      V (J v) = (2 : ℝ) • (M⁻¹ * V v * A - V v) ∧ Y (J v) = τ⁻¹ • (L + Lᵀ - Y v) := by
    simpa only [J, hUview, hYview, hVview, M, F] using
      (coordinateField_jacobian_invariant_blocks hτ hA p v heq).2
  have hRatesC (v : E) :
      let D := Matrix.diagonal σ
      let L := D⁻¹ * (Uc v - Yc v) * D
      Uc (J v) = (2 : ℝ) • (L - Uc v) ∧ Yc (J v) = τ⁻¹ • (L + Lᵀ - Yc v) := by
    have h := hRates v
    change (Qᵀ * U (J v) * Q = _) ∧ (Qᵀ * Y (J v) * Q = _)
    rw [h.1, h.2.2]
    exact selectedBlock_rates_under_orthogonal_change τ hQl hQr hM hDiagM (U v) (Y v)
  have hExt (v : E) (i : Fin k) (j : Fin n) : Vc (J v) i j =
      (2 * (ρ j / σ i - 1)) * Vc v i j := by
    change (Qᵀ * V (J v) * P) i j = _
    rw [(hRates v).2.1]
    exact complementaryBlock_rates_under_orthogonal_changes hQl hQr hPr hM hσ hDiagM hDiagA
      (V v) i j
  have hSym (v : E) : (Yc v).IsSymm := by
    change (Qᵀ * Y v * Q)ᵀ = Qᵀ * Y v * Q
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      show (Y v)ᵀ = Y v from (symOf_isSymm v.2).eq]
  let Pairs := {ij : Fin k × Fin k // ij.1 < ij.2}
  let B2 (i : Fin k) : E →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi
    ![(matrixEntryMap i i).comp Uc, (matrixEntryMap i i).comp Yc]
  let B3 (ij : Pairs) : E →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi
    ![(matrixEntryMap ij.1.1 ij.1.2).comp Uc, (matrixEntryMap ij.1.2 ij.1.1).comp Uc,
      (matrixEntryMap ij.1.1 ij.1.2).comp Yc]
  have hB2 (i : Fin k) (v : E) : B2 i v = ![Uc v i i, Yc v i i] := by
    funext a
    fin_cases a <;> rfl
  have hB3 (ij : Pairs) (v : E) : B3 ij v =
      ![Uc v ij.1.1 ij.1.2, Uc v ij.1.2 ij.1.1, Yc v ij.1.1 ij.1.2] := by
    funext a
    fin_cases a <;> rfl
  have hB2rate (v : E) (i : Fin k) : B2 i (J v) = diagonalSelectedBlock τ *ᵥ B2 i v := by
    rw [hB2 i (J v), hB2 i v, (hRatesC v).1, (hRatesC v).2]
    exact (selectedBlock_rates_in_diagonal_basis τ σ hσ (Uc v) (Yc v) (hSym v)).1 i
  have hB3rate (v : E) (ij : Pairs) : B3 ij (J v) =
      offDiagonalSelectedBlock τ (σ ij.1.2 / σ ij.1.1) *ᵥ B3 ij v := by
    rw [hB3 ij (J v), hB3 ij v, (hRatesC v).1, (hRatesC v).2]
    exact (selectedBlock_rates_in_diagonal_basis τ σ hσ (Uc v) (Yc v) (hSym v)).2 _ _ ij.2
  obtain ⟨b₂, e₂, _, hEig₂⟩ := diagonalSelectedBlock_has_eigenbasis hτ hhalf
  choose b₃ e₃ _ _ _ hEig₃ using fun ij : Pairs =>
    offDiagonalSelectedBlock_has_eigenbasis hτ hhalf (div_pos (hσ ij.1.2) (hσ ij.1.1))
  let Index := (Fin k × Fin n) ⊕ ((Fin k × Fin 2) ⊕ (Pairs × Fin 3))
  let l : Index → E →ₗ[ℝ] ℝ
    | .inl (i,j) => (matrixEntryMap i j).comp Vc
    | .inr (.inl (i,j)) => (b₂.coord j).comp (B2 i)
    | .inr (.inr (ij,j)) => ((b₃ ij).coord j).comp (B3 ij)
  let r : Index → ℝ
    | .inl (i,j) => 2 * (ρ j / σ i - 1)
    | .inr (.inl (_,j)) => e₂ j
    | .inr (.inr (ij,j)) => e₃ ij j
  apply diagonal_coordinates_of_separating_eigenfunctionals J l r
  · rintro (⟨i,j⟩ | (⟨i,j⟩ | ⟨ij,j⟩)) v
    · exact hExt v i j
    · change b₂.coord j (B2 i (J v)) = e₂ j * b₂.coord j (B2 i v)
      rw [hB2rate]
      exact eigenbasis_coord_mulVec _ b₂ e₂ hEig₂ _ _
    · change (b₃ ij).coord j (B3 ij (J v)) = e₃ ij j * (b₃ ij).coord j (B3 ij v)
      rw [hB3rate]
      exact eigenbasis_coord_mulVec _ (b₃ ij) (e₃ ij) (hEig₃ ij) _ _
  · intro v hv
    have hVzero : Vc v = 0 := by
      ext i j
      exact hv (.inl (i,j))
    have hB2zero (i : Fin k) : B2 i v = 0 := by
      apply b₂.equivFun.injective
      funext j
      simpa [Basis.equivFun_apply, Basis.coord_apply] using hv (.inr (.inl (i,j)))
    have hB3zero (ij : Pairs) : B3 ij v = 0 := by
      apply (b₃ ij).equivFun.injective
      funext j
      simpa [Basis.equivFun_apply, Basis.coord_apply] using hv (.inr (.inr (ij,j)))
    have hDiagZero (i : Fin k) : Uc v i i = 0 ∧ Yc v i i = 0 := by
      have h := hB2zero i
      rw [hB2] at h
      exact ⟨congrFun h 0, congrFun h 1⟩
    have hPairZero (ij : Pairs) : Uc v ij.1.1 ij.1.2 = 0 ∧ Uc v ij.1.2 ij.1.1 = 0 ∧
        Yc v ij.1.1 ij.1.2 = 0 := by
      have h := hB3zero ij
      rw [hB3] at h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    have hUzero : Uc v = 0 := by
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hPairZero ⟨(i,j), h⟩).1
      · exact (hDiagZero i).1
      · exact (hPairZero ⟨(j,i), h⟩).2.1
    have hYzero : Yc v = 0 := by
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hPairZero ⟨(i,j), h⟩).2.2
      · exact (hDiagZero i).2
      · rw [← (hSym v).apply i j]
        exact (hPairZero ⟨(j,i), h⟩).2.2
    have hU : U v = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hQr hUzero
    have hV : V v = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hPr hVzero
    have hY : symOf v.2 = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hQr hYzero
    apply Prod.ext
    · simpa only [hVview, hU, Matrix.zero_mul, sub_zero] using hV
    · funext ij
      simpa only [symOf, Matrix.of_apply, dif_pos ij.2, Matrix.zero_apply, Pi.zero_apply] using
        congrArg (fun N : Weight k k => N ij.1.1 ij.1.2) hY

/-- A nonprincipal equilibrium has a genuinely expanding cone for the exponential
of its original coordinate Jacobian at every positive time. -/
theorem nonprincipal_equilibrium_exponential_cone {τ T : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hT : 0 < T) {A : Weight n n} (hA : A.IsSymm) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c) :
    ∃ (m : ℕ) (r : Fin m → ℝ), Nonempty {i // ¬r i ≤ 0} ∧
      ∃ (e : InitialCoordinates k n ≃L[ℝ] (({i // r i ≤ 0} → ℝ) × ({i // ¬r i ≤ 0} → ℝ)))
        (b : ℝ), 1 < b ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
          let w := e (NormedSpace.exp ℝ (T • fderiv ℝ (coordinateField τ A) p) (e.symm v))
          ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖ := by
  obtain ⟨m, e, r, hDiag⟩ := interior_jacobian_has_real_diagonal_coordinates hτ hhalf hA heq
  obtain ⟨v, η, hv, hη, hEig⟩ :=
    exists_positive_eigendirection_of_nonprincipal_equilibrium hτ hA hc heq hwrong
  have hNonzero : ∃ i, e v i ≠ 0 := by
    by_contra! h
    apply hv
    apply e.injective
    simpa only [map_zero] using funext h
  obtain ⟨i, hi⟩ := hNonzero
  have h := hDiag v i
  rw [hEig, map_smul, Pi.smul_apply, smul_eq_mul] at h
  have hi' : 0 < r i := (mul_right_cancel₀ hi h) ▸ hη
  exact ⟨m, r, ⟨⟨i, not_le_of_gt hi'⟩⟩,
    cone_of_real_diagonal_coordinates _ e r hDiag ⟨i, hi'⟩ hT⟩

end HebbianPCA
