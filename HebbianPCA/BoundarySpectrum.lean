import HebbianPCA.BoundaryField

open scoped Matrix

namespace HebbianPCA

variable {k n : ℕ}

/-- The whole filter block is diagonal in the tensor product of two real
orthogonal eigenframes. Repeated and zero eigenvalues are allowed. -/
theorem boundary_block_diagonal_coordinates {K : Weight k k} {H : Weight n n}
    (hK : K.IsHermitian) (hH : H.IsHermitian) :
    ∃ (P : Weight k k) (Q : Weight n n), Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ (Y : Weight k n) i j,
        (Pᵀ * (K * Y * H) * Q) i j =
          (hK.eigenvalues i * hH.eigenvalues j) * (Pᵀ * Y * Q) i j := by
  let P : Weight k k := hK.eigenvectorUnitary
  let Q : Weight n n := hH.eigenvectorUnitary
  have frame {m : ℕ} {B : Weight m m} (hB : B.IsHermitian) :
      let U : Weight m m := hB.eigenvectorUnitary
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    simp only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact ⟨unitary.coe_star_mul_self _,unitary.coe_mul_star_self _,
      by simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using hB.spectral_theorem⟩
  obtain ⟨hP,hPt,hPK⟩ := frame hK
  obtain ⟨hQ,hQt,hQH⟩ := frame hH
  change Pᵀ * P = 1 at hP
  change Qᵀ * Q = 1 at hQ
  have hL : Pᵀ * K = Matrix.diagonal hK.eigenvalues * Pᵀ := by
    calc Pᵀ * K = Pᵀ * (P * Matrix.diagonal hK.eigenvalues * Pᵀ) :=
           congrArg (Pᵀ * ·) hPK
         _ = _ := by simp only [← Matrix.mul_assoc,hP,Matrix.one_mul]
  have hR : H * Q = Q * Matrix.diagonal hH.eigenvalues := by
    calc H * Q = (Q * Matrix.diagonal hH.eigenvalues * Qᵀ) * Q :=
           congrArg (· * Q) hQH
         _ = _ := by simp only [Matrix.mul_assoc,hQ,Matrix.mul_one]
  refine ⟨P,Q,hP,hPt,hQ,hQt,?_⟩
  intro Y i j
  have hid : Pᵀ * (K * Y * H) * Q =
      Matrix.diagonal hK.eigenvalues * (Pᵀ * Y * Q) * Matrix.diagonal hH.eigenvalues := by
    calc Pᵀ * (K * Y * H) * Q = (Pᵀ * K) * Y * (H * Q) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hL,hR]; simp only [Matrix.mul_assoc]
  rw [hid,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

/-- At a boundary equilibrium the full Jacobian has zero lateral and clock
components. The filter component also receives the indicated forcing from
the lateral and clock perturbations. -/
theorem boundaryField_fderiv_apply (q : ℝ) (A : Weight n n) (p v : ExtendedCoordinates k n)
    (hμ : p.2 = 0) (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    let K := symOf p.1.2
    let G := Matrix.of p.1.1
    let Y := Matrix.of v.1.1
    fderiv ℝ (extendedField q A) p v =
      (((symOf v.1.2 * G + K * Y) * (q • A - Gᵀ * G) + ((1-q)*v.2) • G,0),0) := by
  let X (s : ℝ) := p + s • v
  let B (s : ℝ) : Weight k k := symOf (X s).1.2
  let F (s : ℝ) : Weight k n := Matrix.of (X s).1.1
  let Z := symOf v.1.2
  let Y := Matrix.of v.1.1
  have hx : X 0 = p := by simp [X]
  have dx : HasDerivAt X v 0 := by simpa [X] using
    (((hasDerivAt_id (0:ℝ)).smul_const v).const_add p)
  have dm : HasDerivAt (fun s => (X s).2) v.2 0 := by
    simpa [X] using ((hasDerivAt_mul_const (x := (0:ℝ)) v.2).const_add p.2)
  have dB (i j : Fin k) : HasDerivAt (fun s => B s i j) (Z i j) 0 := by
    have h (a : UpperTriangular k) : HasDerivAt (fun s => (X s).1.2 a) (v.1.2 a) 0 := by
      simpa [X] using ((hasDerivAt_mul_const (x := (0:ℝ)) (v.1.2 a)).const_add (p.1.2 a))
    by_cases hij : i ≤ j <;> simp only [B,Z,symOf,Matrix.of_apply,hij,dite_true,dite_false] <;> apply h
  have dF (i j) : HasDerivAt (fun s => F s i j) (Y i j) 0 := by
    simpa [X,F,Y] using ((hasDerivAt_mul_const (x := (0:ℝ)) (v.1.1 i j)).const_add (p.1.1 i j))
  have hz : B 0 * F 0 = 0 := by simpa only [B,F,hx] using hKG
  have hzt : (F 0)ᵀ * B 0 = 0 := by
    simpa only [Matrix.transpose_mul,(symOf_isSymm (X 0).1.2).eq, Matrix.transpose_zero,B] using
      congrArg Matrix.transpose hz
  have dBF := hasDerivAt_mul_apply dB dF
  have dFTB := hasDerivAt_mul_apply (X := fun s => (F s)ᵀ) (X' := Yᵀ) (fun i j => dF j i) dB
  have dGram := hasDerivAt_mul_apply (X := fun s => (F s)ᵀ) (X' := Yᵀ) (fun i j => dF j i) dF
  have dH (i j) : HasDerivAt (fun s => (q • A - (F s)ᵀ * F s) i j)
      ((-(Yᵀ * F 0 + (F 0)ᵀ * Y)) i j) 0 := by
    simpa only [Matrix.sub_apply, Matrix.neg_apply,zero_sub] using
      (hasDerivAt_const (0:ℝ) ((q • A) i j)).sub (dGram i j)
  have dm0 : (X 0).2 = 0 := hx ▸ hμ
  have dg (i j) := (hasDerivAt_mul_apply dBF dH i j).add
    (((dm.const_mul (1-q)).mul (dF i j)))
  have dk (i j) := (hasDerivAt_mul_apply dBF dFTB i j).neg
  have dd := (dm.mul dm).neg
  have hd := ((contDiff_extendedField (k := k) q A).differentiable le_rfl (X 0)).hasFDerivAt.comp_hasDerivAt 0 dx
  rw [hx] at hd
  apply hd.unique
  apply HasDerivAt.prodMk
  · apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      simpa only [hz,Matrix.zero_mul,add_zero,dm0,mul_zero,zero_mul,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,extendedField,Function.comp_apply,B,F,Z,Y,hx,hKG,hμ,
        Matrix.zero_apply] using dg i j
    · apply hasDerivAt_pi.mpr
      intro ij
      simpa only [hz,hzt,Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.zero_apply,neg_zero,
        ← Matrix.mul_assoc,Matrix.neg_apply,extendedField,Function.comp_apply,B,F] using dk ij.1.1 ij.1.2
  · simpa only [dm0,mul_zero,zero_mul,add_zero,neg_zero,extendedField,Function.comp_apply] using dd

section Triangular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exp_orbit_derivative (D : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • D) v)
      (D (NormedSpace.exp ℝ (t • D) v)) t := by
  simpa using (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t v)

/-- Exponentiation preserves left eigenvectors with the exponential multiplier. -/
theorem eigenfunctional_exp_apply (D : E →L[ℝ] E) (l : E →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ v, l (D v) = a * l v) (v : E) (t : ℝ) :
    l (NormedSpace.exp ℝ (t • D) v) = Real.exp (t*a) * l v := by
  let y (s : ℝ) := l (NormedSpace.exp ℝ (s • D) v)
  have dy (s : ℝ) : HasDerivAt y (a * y s) s := by
    simpa only [y,h] using l.hasFDerivAt.comp_hasDerivAt s (exp_orbit_derivative D v s)
  have de (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u*a)))
      (Real.exp (-(s*a)) * -a) s := by
    simpa using ((hasDerivAt_mul_const (x := s) a).neg.exp)
  have dz (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u*a)) * y u) 0 s := by
    convert (de s).mul (dy s) using 1
    ring
  have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
  simp only [zero_mul,neg_zero,Real.exp_zero,one_mul,y,zero_smul,NormedSpace.exp_zero,
    ContinuousLinearMap.one_apply,Real.exp_neg] at eq
  calc _ = Real.exp (t*a) * ((Real.exp (t*a))⁻¹ *
        l (NormedSpace.exp ℝ (t • D) v)) := by rw [← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
       _ = _ := by rw [eq]

/-- Evaluate an exponential in a triangular coordinate. The linear growth at
zero rate is the possible Jordan coupling between the neutral directions. -/
theorem triangular_exp_coordinate (D : E →L[ℝ] E) (l b : E →L[ℝ] ℝ) (a : ℝ)
    (hl : ∀ v, l (D v) = a * l v + b v) (hb : ∀ v, b (D v) = 0) (v : E) (t : ℝ) :
    l (NormedSpace.exp ℝ (t • D) v) = Real.exp (t*a) * l v +
      (if a = 0 then t else (Real.exp (t*a)-1)/a) * b v := by
  have bfix (s : ℝ) : b (NormedSpace.exp ℝ (s • D) v) = b v := by
    simpa using eigenfunctional_exp_apply D b 0 (by simpa using hb) v s
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero,Real.exp_zero,one_mul,if_true]
    let y (s : ℝ) := l (NormedSpace.exp ℝ (s • D) v)
    have dy (s : ℝ) : HasDerivAt y (b v) s := by
      simpa only [y,hl,zero_mul,zero_add,bfix] using l.hasFDerivAt.comp_hasDerivAt s (exp_orbit_derivative D v s)
    have dz (s : ℝ) : HasDerivAt (fun u : ℝ => y u - u * b v) 0 s := by
      simpa using (dy s).sub (hasDerivAt_mul_const (x := s) (b v))
    have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
    simpa only [sub_eq_iff_eq_add,zero_mul,sub_zero,y,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply] using eq
  · simp only [ha,if_false]
    let z := l + a⁻¹ • b
    have hz (w : E) : z (D w) = a * z w := by
      simp only [z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hl,hb]
      field_simp
      ring
    have eq := eigenfunctional_exp_apply D z a hz v t
    simp only [z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,bfix] at eq
    rw [div_eq_mul_inv]
    linarith only [eq]

end Triangular

end HebbianPCA
