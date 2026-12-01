import HebbianPCA.TriangularCone

open scoped Matrix

namespace HebbianPCA

variable {k n : ℕ}

private noncomputable def frameEquiv (P : Weight k k) (Q : Weight n n)
    (hP : Pᵀ * P = 1) (hPt : P * Pᵀ = 1) (hQ : Qᵀ * Q = 1) (hQt : Q * Qᵀ = 1) :
    (Fin k → Fin n → ℝ) ≃ₗ[ℝ] (Fin k × Fin n → ℝ) where
  toFun y i := (Pᵀ * Matrix.of y * Q) i.1 i.2
  invFun y := P * Matrix.of (fun i j => y (i,j)) * Qᵀ
  left_inv y := by
    change P * (Pᵀ * Matrix.of y * Q) * Qᵀ = Matrix.of y
    calc _ = (P * Pᵀ) * Matrix.of y * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hPt,hQt,Matrix.one_mul,Matrix.mul_one]
  right_inv y := by
    funext ⟨i,j⟩
    let Y : Weight k n := Matrix.of fun i j => y (i,j)
    change (Pᵀ * (P * Y * Qᵀ) * Q) i j = Y i j
    have h : Pᵀ * (P * Y * Qᵀ) * Q = (Pᵀ * P) * Y * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    rw [h,hP,hQ,Matrix.one_mul,Matrix.mul_one]
  map_add' u v := by
    funext i
    change (Pᵀ * (Matrix.of u + Matrix.of v) * Q) i.1 i.2 = _
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c v := by
    funext i
    change (Pᵀ * (c • Matrix.of v) * Q) i.1 i.2 = _
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

private noncomputable def splitRates {I : Type*} (a : I → ℝ) :
    (I → ℝ) ≃ₗ[ℝ] (({i // a i ≤ 0} → ℝ) × ({i // ¬ a i ≤ 0} → ℝ)) :=
  { Equiv.piEquivPiSubtypeProd (fun i => a i ≤ 0) (fun _ => ℝ) with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev BoundaryParameters (k : ℕ) := (UpperTriangular k → ℝ) × ℝ

private noncomputable def regroup (k n : ℕ) : ExtendedCoordinates k n ≃ₗ[ℝ]
    (BoundaryParameters k × (Fin k → Fin n → ℝ)) where
  toFun x := ((x.1.2,x.2),x.1.1)
  invFun y := ((y.2,y.1.1),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def boundaryChart (P : Weight k k) (Q : Weight n n)
    (hP : Pᵀ * P = 1) (hPt : P * Pᵀ = 1) (hQ : Qᵀ * Q = 1) (hQt : Q * Qᵀ = 1)
    (a : Fin k × Fin n → ℝ) :
    ExtendedCoordinates k n ≃L[ℝ]
      ((BoundaryParameters k × ({i // a i ≤ 0} → ℝ)) × ({i // ¬ a i ≤ 0} → ℝ)) :=
  ((regroup k n).trans (((LinearEquiv.refl ℝ (BoundaryParameters k)).prodCongr
    ((frameEquiv P Q hP hPt hQ hQt).trans (splitRates a))).trans
      (LinearEquiv.prodAssoc ℝ _ _ _).symm)).toContinuousLinearEquiv

theorem exp_conjugate_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (e : E ≃L[ℝ] F) (D : E →L[ℝ] E) (v : F) (t : ℝ) :
    NormedSpace.exp ℝ (t • (e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap))) v =
      e (NormedSpace.exp ℝ (t • D) (e.symm v)) := by
  let L := e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)
  have hpow (n : ℕ) : ((t • L)^n) v = e (((t • D)^n) (e.symm v)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ih,pow_succ',ContinuousLinearMap.mul_apply]
      simp [L]
  have h₁ := (ContinuousLinearMap.apply ℝ F v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L))
  have h₂ := e.toContinuousLinearMap.hasSum ((ContinuousLinearMap.apply ℝ E (e.symm v)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • D)))
  apply HasSum.unique h₁
  simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,hpow,
    map_smul,ContinuousLinearEquiv.coe_coe] using h₂

/-- In a neighborhood of each singular boundary equilibrium the derivative of
the time map has a strictly expanding cone after a linear change of variables. -/
theorem boundary_linear_cone {q t : ℝ} (hkn : k < n) (hq : 0 < q) (ht : 0 < t)
    {A : Weight n n} (hA : A.PosDef) (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hK : (symOf p.1.2).PosSemidef) (hne : symOf p.1.2 ≠ 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    let D := fderiv ℝ (extendedField q A) p
    ∃ a : Fin k × Fin n → ℝ, Nonempty {i // ¬ a i ≤ 0} ∧
      ∃ e : ExtendedCoordinates k n ≃L[ℝ]
        ((BoundaryParameters k × ({i // a i ≤ 0} → ℝ)) × ({i // ¬ a i ≤ 0} → ℝ)),
      ∃ d h : ℝ, d < h ∧ 1 < h ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
        ‖(e (NormedSpace.exp ℝ (t • D) (e.symm v))).1‖ ≤ d * ‖v.2‖ ∧
        h * ‖v.2‖ ≤ ‖(e (NormedSpace.exp ℝ (t • D) (e.symm v))).2‖ := by
  classical
  let G := Matrix.of p.1.1
  let K := symOf p.1.2
  let H := q • A - Gᵀ * G
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA.isHermitian.eq,
      Matrix.conjTranspose_eq_transpose_of_trivial,show Aᵀ = A by simpa using hA.isHermitian.eq]
  obtain ⟨P,Q,hP,hPt,hQ,hQt,hdiag⟩ := boundary_block_diagonal_coordinates hK.isHermitian hH
  let a (i : Fin k × Fin n) := hK.isHermitian.eigenvalues i.1 * hH.eigenvalues i.2
  obtain ⟨Δ,c,hc,hΔ,heig⟩ := exists_positive_eigenmatrix_of_boundary_block hkn hA hq G hK hne
  let fr := frameEquiv P Q hP hPt hQ hQt
  have hfr : fr Δ ≠ 0 := fun hz => hΔ (fr.injective (hz.trans fr.map_zero.symm))
  obtain ⟨ij,hij⟩ := Function.ne_iff.mp hfr
  have hi := hdiag Δ ij.1 ij.2
  change (Pᵀ * (K * Δ * H) * Q) ij.1 ij.2 = a ij * fr Δ ij at hi
  change K * Δ * H = c • Δ at heig
  rw [heig,Matrix.mul_smul,Matrix.smul_mul] at hi
  change c * fr Δ ij = a ij * fr Δ ij at hi
  have heqa := mul_right_cancel₀ hij hi
  haveI : Nonempty {i // ¬ a i ≤ 0} := ⟨ij,not_le.mpr (heqa ▸ hc)⟩
  let e := boundaryChart P Q hP hPt hQ hQt a
  let D := fderiv ℝ (extendedField q A) p
  let L := e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)
  have hpar (w) : (L w).1.1 = 0 := by
    change (((D (e.symm w)).1.2,(D (e.symm w)).2) : BoundaryParameters k) = 0
    rw [show D (e.symm w) = _ from boundaryField_fderiv_apply q A p (e.symm w) hμ hKG]
    rfl
  have hcoord (w) (hw : w.1.1 = 0) (i : Fin k × Fin n) :
      fr (D (e.symm w)).1.1 i = a i * fr (e.symm w).1.1 i := by
    have hp : ((e.symm w).1.2,(e.symm w).2) = (0 : BoundaryParameters k) := by
      change (e (e.symm w)).1.1 = _
      rw [e.apply_symm_apply,hw]
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    change (e.symm w).1.2 = 0 at h₁
    change (e.symm w).2 = 0 at h₂
    have hz : symOf (0 : UpperTriangular k → ℝ) = 0 := by ext i j; simp [symOf]
    rw [show D (e.symm w) = _ from boundaryField_fderiv_apply q A p (e.symm w) hμ hKG]
    simp only [h₁,h₂,hz,Matrix.zero_mul,zero_add,mul_zero,zero_smul,add_zero]
    exact hdiag (Matrix.of (e.symm w).1.1) i.1 i.2
  have hleft (w) (hw : w.1.1 = 0) (i : {i // a i ≤ 0}) :
      (L w).1.2 i = a i * w.1.2 i := by
    have h := hcoord w hw i
    change (L w).1.2 i = a i * (e (e.symm w)).1.2 i at h
    simpa using h
  have hright (w) (hw : w.1.1 = 0) (i : {i // ¬ a i ≤ 0}) :
      (L w).2 i = a i * w.2 i := by
    have h := hcoord w hw i
    change (L w).2 i = a i * (e (e.symm w)).2 i at h
    simpa using h
  obtain ⟨g,d,h,hd,hh,hcone⟩ := cone_of_diagonal_generator L _ _ (fun i => i.2)
    (fun i => lt_of_not_ge i.2) hpar hleft hright ht
  refine ⟨a,inferInstance,e.trans g,d,h,hd,hh,fun w hw => ?_⟩
  have hh' := hcone w hw
  rwa [show NormedSpace.exp ℝ (t • L) (g.symm w) = _ from exp_conjugate_apply e D (g.symm w) t] at hh'

end HebbianPCA
