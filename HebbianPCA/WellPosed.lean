import HebbianPCA.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-! Existence and uniqueness in the independent coordinates of the weight matrices. -/

open Filter Set Metric
open scoped BigOperators Matrix NNReal Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- The original vector field in the feedforward and upper-triangular lateral coordinates. -/
noncomputable def coordinateField (τ : ℝ) (A : Weight n n) (x : InitialCoordinates k n) :
    InitialCoordinates k n :=
  let W := Matrix.of x.1
  let M := symOf x.2
  (fun i j => rhsW A W M i j, fun ij => rhsM τ A W M ij.1.1 ij.1.2)

private theorem rhsM_isSymm (τ : ℝ) {A : Weight n n} (hA : A.IsSymm)
    (W : Weight k n) {M : Weight k k} (hM : M.IsSymm) : (rhsM τ A W M).IsSymm := by
  have hInv : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.eq]
  change (rhsM τ A W M)ᵀ = rhsM τ A W M
  simp only [rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, hInv, hA.eq, hM.eq, Matrix.mul_assoc]

private theorem contDiffAt_matrix_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {X : E → Weight a b} {Y : E → Weight b c} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p)
    (hY : ∀ i j, ContDiffAt ℝ 1 (fun x => Y x i j) p) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ 1 (fun x => (X x * Y x) i j) p := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (hX i l).mul (hY l j)

private theorem contDiffAt_matrix_det_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p) :
    ContDiffAt ℝ 1 (fun x => (X x).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hX (σ i) i)

private theorem contDiffAt_matrix_inv_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p) (hdet : (X p).det ≠ 0)
    (i j : Fin k) : ContDiffAt ℝ 1 (fun x => (X x)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((contDiffAt_matrix_det_entries hX).inv hdet).mul
  apply contDiffAt_matrix_det_entries
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne h] using hX a b

private theorem contDiff_symOf_entries (i j : Fin k) :
    ContDiff ℝ 1 (fun u : UpperTriangular k → ℝ => symOf u i j) := by
  by_cases h : i ≤ j
  · simpa only [symOf, Matrix.of_apply, dif_pos h] using
      (contDiff_apply ℝ ℝ (n := 1) (⟨(i, j), h⟩ : UpperTriangular k))
  · simpa only [symOf, Matrix.of_apply, dif_neg h] using
      (contDiff_apply ℝ ℝ (n := 1) (⟨(j, i), le_of_not_ge h⟩ : UpperTriangular k))

/-- The coordinate vector field is continuously differentiable wherever the lateral matrix
is invertible. -/
theorem contDiffAt_coordinateField (τ : ℝ) (A : Weight n n) (x : InitialCoordinates k n)
    (hdet : (symOf x.2).det ≠ 0) : ContDiffAt ℝ 1 (coordinateField τ A) x := by
  let W : InitialCoordinates k n → Weight k n := fun y => Matrix.of y.1
  let M : InitialCoordinates k n → Weight k k := fun y => symOf y.2
  have hW (i : Fin k) (j : Fin n) : ContDiffAt ℝ 1 (fun y => W y i j) x :=
    ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).contDiffAt
  have hM (i j : Fin k) : ContDiffAt ℝ 1 (fun y => M y i j) x :=
    ((contDiff_symOf_entries i j).comp contDiff_snd).contDiffAt
  have hInv := contDiffAt_matrix_inv_entries hM hdet
  have hKWA : ∀ i j, ContDiffAt ℝ 1 (fun y => ((M y)⁻¹ * W y * A) i j) x :=
    contDiffAt_matrix_mul_entries (contDiffAt_matrix_mul_entries hInv hW)
      (fun _ _ => contDiffAt_const)
  have hCov : ∀ i j, ContDiffAt ℝ 1 (fun y => ((M y)⁻¹ * W y * A * (W y)ᵀ * (M y)⁻¹) i j) x :=
    contDiffAt_matrix_mul_entries (contDiffAt_matrix_mul_entries hKWA (fun i j => hW j i)) hInv
  have hFeed : ContDiffAt ℝ 1 (fun y i j => rhsW A (W y) (M y) i j) x := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    simp only [rhsW, filters, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact contDiffAt_const.mul ((hKWA i j).sub (hW i j))
  have hLateral : ContDiffAt ℝ 1
      (fun y (ij : UpperTriangular k) => rhsM τ A (W y) (M y) ij.1.1 ij.1.2) x := by
    refine contDiffAt_pi.mpr fun ij => ?_
    simp only [rhsM, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact contDiffAt_const.mul ((hCov ij.1.1 ij.1.2).sub (hM ij.1.1 ij.1.2))
  exact hFeed.prodMk hLateral

private theorem hasDerivWithinAt_apply_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f v s t) (L : E →L[ℝ] F) :
    HasDerivWithinAt (fun u => L (f u)) (L v) s t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t h

/-- The derivative in independent coordinates is equivalent to both matrix ODEs entrywise. -/
theorem hasDerivWithinAt_coordinateField_iff (τ : ℝ) {A : Weight n n} (hA : A.IsSymm)
    (x : ℝ → InitialCoordinates k n) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt x (coordinateField τ A (x t)) s t ↔
      (∀ i j, HasDerivWithinAt (fun u => (x u).1 i j)
        (rhsW A (Matrix.of (x t).1) (symOf (x t).2) i j) s t) ∧
      (∀ i j, HasDerivWithinAt (fun u => symOf (x u).2 i j)
        (rhsM τ A (Matrix.of (x t).1) (symOf (x t).2) i j) s t) := by
  constructor
  · intro h
    have hW := hasDerivWithinAt_apply_linear h
      (ContinuousLinearMap.fst ℝ (Fin k → Fin n → ℝ) (UpperTriangular k → ℝ))
    have hU := hasDerivWithinAt_apply_linear h
      (ContinuousLinearMap.snd ℝ (Fin k → Fin n → ℝ) (UpperTriangular k → ℝ))
    have hUpper (ij : UpperTriangular k) : HasDerivWithinAt (fun u => (x u).2 ij)
        (rhsM τ A (Matrix.of (x t).1) (symOf (x t).2) ij.1.1 ij.1.2) s t :=
      hasDerivWithinAt_pi.mp hU ij
    refine ⟨fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hW i) j, ?_⟩
    intro i j
    by_cases hij : i ≤ j
    · simpa only [symOf, Matrix.of_apply, dif_pos hij] using hUpper ⟨(i, j), hij⟩
    · have hSym := rhsM_isSymm τ hA (Matrix.of (x t).1) (symOf_isSymm (x t).2)
      have hRate : rhsM τ A (Matrix.of (x t).1) (symOf (x t).2) j i =
          rhsM τ A (Matrix.of (x t).1) (symOf (x t).2) i j :=
        congrArg (fun X : Weight k k => X i j) hSym.eq
      simpa only [symOf, Matrix.of_apply, dif_neg hij] using
        (hUpper ⟨(j, i), le_of_not_ge hij⟩).congr_deriv hRate
  · rintro ⟨hW, hM⟩
    have hw : HasDerivWithinAt (fun u => (x u).1) (coordinateField τ A (x t)).1 s t :=
      hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hW i)
    have hm : HasDerivWithinAt (fun u => (x u).2) (coordinateField τ A (x t)).2 s t := by
      refine hasDerivWithinAt_pi.mpr fun ij => ?_
      simpa only [coordinateField, symOf, Matrix.of_apply, dif_pos ij.2] using hM ij.1.1 ij.1.2
    exact hw.prodMk hm

/-- The coordinate equation on a closed forward-time interval. -/
def CoordinateSolutionOn (τ : ℝ) (A : Weight n n) (x : ℝ → InitialCoordinates k n) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (coordinateField τ A (x t)) (Icc a b) t

private theorem hasDerivWithinAt_quadratic {M : ℝ → Weight k k} {Mrate : Weight k k}
    {s : Set ℝ} {t : ℝ} (v : Fin k → ℝ)
    (h : ∀ i j, HasDerivWithinAt (fun u => M u i j) (Mrate i j) s t) :
    HasDerivWithinAt (fun u => dotProduct (star v) (M u *ᵥ v))
      (dotProduct (star v) (Mrate *ᵥ v)) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (h i j).mul_const (v j)).const_mul (star v i)

private theorem covariance_force_posSemidef {A : Weight n n} (hA : A.PosSemidef)
    (W : Weight k n) {M : Weight k k} (hM : M.IsSymm) :
    (M⁻¹ * W * A * Wᵀ * M⁻¹).PosSemidef := by
  have hInv : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.eq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hInv, Matrix.mul_assoc]
    using hA.mul_mul_conjTranspose_same (M⁻¹ * W)

/-- The lateral Gram forcing is positive semidefinite. The forward comparison holds on
each local interval and does not assume its solution already stays positive definite. -/
theorem CoordinateSolutionOn.lateral_comparison {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {x : ℝ → InitialCoordinates k n} {a b : ℝ}
    (h : CoordinateSolutionOn τ A x a b) {t : ℝ} (ht : t ∈ Icc a b) :
    (symOf (x t).2 - Real.exp (-(τ⁻¹ * (t - a))) • symOf (x a).2).PosSemidef := by
  let W : ℝ → Weight k n := fun u => Matrix.of (x u).1
  let M : ℝ → Weight k k := fun u => symOf (x u).2
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hM (u : ℝ) : (M u).IsSymm := symOf_isSymm (x u).2
  constructor
  · change (M t - Real.exp (-(τ⁻¹ * (t - a))) • M a)ᴴ =
      M t - Real.exp (-(τ⁻¹ * (t - a))) • M a
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul,
      (hM a).eq, (hM t).eq]
  · intro v
    let quadratic (X : Weight k k) := dotProduct (star v) (X *ᵥ v)
    let Q (u : ℝ) := (M u)⁻¹ * W u * A * (W u)ᵀ * (M u)⁻¹
    let f (u : ℝ) := Real.exp (τ⁻¹ * (u - a)) * quadratic (M u)
    let rate (u : ℝ) := (Real.exp (τ⁻¹ * (u - a)) * τ⁻¹) * quadratic (Q u)
    have hRate (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt f (rate u) (Icc a b) u := by
      have hE : HasDerivAt (fun w : ℝ => Real.exp (τ⁻¹ * (w - a)))
          (Real.exp (τ⁻¹ * (u - a)) * τ⁻¹) u := by
        simpa using (((hasDerivAt_id u).sub_const a).const_mul τ⁻¹).exp
      have hm' := (hasDerivWithinAt_coordinateField_iff τ hAs x (Icc a b) u).mp (h u hu) |>.2
      convert hE.hasDerivWithinAt.mul (hasDerivWithinAt_quadratic v hm') using 1
      dsimp only [rate, quadratic, rhsM, W, M, Q]
      simp only [Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul]
      ring
    have hmono : MonotoneOn f (Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun u hu => (hRate u hu).continuousWithinAt)
        (fun u hu => (hRate u (interior_subset hu)).mono interior_subset)
        (fun u _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hτ.le))
          ((covariance_force_posSemidef hA (W u) (hM u)).2 v))
    have hWeighted := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    change Real.exp (τ⁻¹ * (a - a)) * quadratic (M a) ≤
      Real.exp (τ⁻¹ * (t - a)) * quadratic (M t) at hWeighted
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hWeighted
    have hScaled := mul_le_mul_of_nonneg_left hWeighted (Real.exp_pos (-(τ⁻¹ * (t - a)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hScaled
    simpa only [M, quadratic, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hScaled

private theorem posDef_smul_real {M : Weight k k} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • M).PosDef := by
  refine ⟨?_, fun v hv => ?_⟩
  · change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    have hSym : Mᵀ = M := by simpa using hM.isHermitian.eq
    rw [hSym]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (hM.2 v hv)

theorem CoordinateSolutionOn.posDef {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {x : ℝ → InitialCoordinates k n} {a b : ℝ}
    (h : CoordinateSolutionOn τ A x a b) (h₀ : (symOf (x a).2).PosDef)
    {t : ℝ} (ht : t ∈ Icc a b) : (symOf (x t).2).PosDef := by
  simpa only [sub_add_cancel] using
    Matrix.PosDef.posSemidef_add (h.lateral_comparison hτ hA ht)
      (posDef_smul_real h₀ (Real.exp_pos (-(τ⁻¹ * (t - a)))))

/-- Picard-Lindelöf produces a forward segment through every admissible point. -/
theorem exists_coordinateSolutionOn {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    (a : ℝ) (x₀ : InitialCoordinates k n) (h₀ : (symOf x₀.2).PosDef) :
    ∃ b > a, ∃ x : ℝ → InitialCoordinates k n, x a = x₀ ∧ CoordinateSolutionOn τ A x a b ∧
      ∀ t ∈ Icc a b, (symOf (x t).2).PosDef := by
  obtain ⟨x, hInit, ε, hε, hDeriv⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt a
    (contDiffAt_coordinateField τ A x₀ h₀.det_pos.ne')
  have hSolve : CoordinateSolutionOn τ A x a (a + ε / 2) := by
    intro t ht
    exact (hDeriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
  exact ⟨a + ε / 2, by linarith, x, hInit, hSolve,
    fun _ ht => hSolve.posDef hτ hA (hInit.symm ▸ h₀) ht⟩

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def SolvesOn (v : E → E) (x : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (v (x t)) (Icc a b) t

private theorem Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[Ici t] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2,
    fun _ hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩

private theorem right_derivative {v : E → E} {f : ℝ → E} {a b t : ℝ}
    (h : SolvesOn v f a b) (ht : t ∈ Ico a b) : HasDerivWithinAt f (v (f t)) (Ici t) t :=
  (h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici ht)

private theorem splice_solutions {v : E → E} {f g : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : SolvesOn v f a b) (hg : SolvesOn v g b c)
    (hfg : f b = g b) : ∃ u, EqOn u f (Icc a b) ∧ EqOn u g (Icc b c) ∧ SolvesOn v u a c := by
  let u (s : ℝ) := if s ≤ b then f s else g s
  have hLeft : EqOn u f (Icc a b) := fun t ht => if_pos ht.2
  have hRight : EqOn u g (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hs
    · subst t
      simpa only [u, if_pos le_rfl] using hfg
    · exact if_neg (not_le_of_gt hs)
  have hDerivLeft (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt u (v (u t)) (Icc a b) t := by
    rw [hLeft ht]
    exact (hf t ht).congr_of_mem (fun _ hs => hLeft hs) ht
  have hDerivRight (t : ℝ) (ht : t ∈ Icc b c) :
      HasDerivWithinAt u (v (u t)) (Icc b c) t := by
    rw [hRight ht]
    exact (hg t ht).congr_of_mem (fun _ hs => hRight hs) ht
  refine ⟨u, hLeft, hRight, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · exact (hDerivLeft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt, fun _ hs => ⟨hs.2.1, hs.1.le⟩⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hDerivLeft _ ⟨hab, le_rfl⟩).union (hDerivRight _ ⟨le_rfl, hbc⟩)
  · exact (hDerivRight t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt, fun _ hs => ⟨hs.1.le, hs.2.2⟩⟩

private theorem fderiv_bound_on_compact {v : E → E} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) :
    ∃ L : ℝ≥0, ∀ x ∈ K, ‖fderiv ℝ v x‖₊ ≤ L := by
  obtain ⟨L, hL⟩ := hK.bddAbove_image
    ((hv.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).nnnorm
  exact ⟨L, fun x hx => hL (mem_image_of_mem _ hx)⟩

private theorem uniform_local_existence [CompleteSpace E] [ProperSpace E]
    {v : E → E} {K U : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hv : ∀ x ∈ U, ContDiffAt ℝ 1 v x) :
    ∃ ε > (0 : ℝ), ∀ x₀ ∈ K, ∀ a : ℝ, ∃ x, x a = x₀ ∧ SolvesOn v x a (a + ε) := by
  obtain ⟨r, hr, hth⟩ := hK.exists_cthickening_subset_open hU hKU
  have hCompact : IsCompact (cthickening r K) := hK.cthickening
  have hSmooth : ContDiffOn ℝ 1 v U := fun x hx => (hv x hx).contDiffWithinAt
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image (hSmooth.continuousOn.mono hth).norm
  obtain ⟨L, hL⟩ := fderiv_bound_on_compact hCompact hth hU hSmooth
  let C' := max 1 C
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  let ε := r / C'
  have hε : 0 < ε := div_pos hr hC'
  refine ⟨ε, hε, fun x₀ hx₀ a => ?_⟩
  have hBall : closedBall x₀ r ⊆ cthickening r K := closedBall_subset_cthickening hx₀ r
  have hPic : IsPicardLindelof (fun _ => v) a a (a + ε) x₀ L r C' :=
    { ht₀ := ⟨le_rfl, le_add_of_nonneg_right hε.le⟩
      hR := hr.le
      lipschitz := fun _ _ => Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x hx => (hv x (hth (hBall hx))).differentiableAt le_rfl)
        (fun x hx => hL x (hBall hx)) (convex_closedBall x₀ r)
      cont := fun _ _ => continuousOn_const
      norm_le := fun _ _ x hx => (hC (mem_image_of_mem _ (hBall hx))).trans (le_max_right _ _)
      C_mul_le_R := by
        rw [add_sub_cancel_left, sub_self, max_eq_left hε.le]
        dsimp only [ε]
        have hCancel : C' * (r / C') = r := by field_simp
        rw [hCancel] }
  exact hPic.exists_forall_hasDerivWithinAt_Icc_eq x₀

private theorem finite_existence_of_compact_bound [CompleteSpace E] [ProperSpace E]
    {v : E → E} {K U : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hv : ∀ x ∈ U, ContDiffAt ℝ 1 v x) (x₀ : E) {T : ℝ} (hT : 0 ≤ T)
    (hBound : ∀ b ∈ Icc 0 T, ∀ x, x 0 = x₀ → SolvesOn v x 0 b → x b ∈ K) :
    ∃ x, x 0 = x₀ ∧ SolvesOn v x 0 T := by
  obtain ⟨ε, hε, hLocal⟩ := uniform_local_existence hK hKU hU hv
  have hStep (j : ℕ) : ∃ x, x 0 = x₀ ∧ SolvesOn v x 0 (min ((j : ℝ) * ε) T) := by
    induction j with
    | zero =>
      refine ⟨fun _ => x₀, rfl, ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT, SolvesOn, Icc_self, mem_singleton_iff,
        forall_eq]
      simp [HasDerivWithinAt, HasDerivAtFilter, HasFDerivWithinAt, nhdsWithin_singleton,
        hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_pure]
      change Asymptotics.IsLittleO (pure (0 : ℝ)) (fun t : ℝ => t • v x₀) (fun t => t)
      exact Asymptotics.isLittleO_pure.mpr (zero_smul ℝ (v x₀))
    | succ j hj =>
      obtain ⟨x, hInit, hSol⟩ := hj
      let b := min ((j : ℝ) * ε) T
      let c := min (((j + 1 : ℕ) : ℝ) * ε) T
      have hb : b ∈ Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
      have hbc : b ≤ c := min_le_min_right _ (by
        rw [Nat.cast_succ]
        nlinarith only [hε])
      have hc : c ≤ b + ε := by
        dsimp only [b, c]
        rw [Nat.cast_succ, add_mul, one_mul]
        by_cases hjT : (j : ℝ) * ε ≤ T
        · rw [min_eq_left hjT]
          exact min_le_left _ _
        · rw [min_eq_right (le_of_not_ge hjT)]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right hε.le)
      obtain ⟨y, hy, hY⟩ := hLocal (x b) (hBound b hb x hInit hSol) b
      have hY' : SolvesOn v y b c := fun t ht =>
        (hY t ⟨ht.1, ht.2.trans hc⟩).mono (Icc_subset_Icc_right hc)
      obtain ⟨z, hz, _, hZ⟩ := splice_solutions hb.1 hbc hSol hY' hy.symm
      exact ⟨z, (hz ⟨le_rfl, hb.1⟩).trans hInit, hZ⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (T / ε)
  have hjT := ((div_lt_iff₀ hε).mp hj).le
  simpa only [min_eq_right hjT] using hStep j

private theorem unique_on_compact_convex {v : E → E} {K U : Set E}
    (hK : IsCompact K) (hConvex : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hv : ∀ x ∈ U, ContDiffAt ℝ 1 v x) {x y : ℝ → E} {a b : ℝ}
    (hX : SolvesOn v x a b) (hY : SolvesOn v y a b)
    (hXK : MapsTo x (Icc a b) K) (hYK : MapsTo y (Icc a b) K) (hXY : x a = y a) :
    EqOn x y (Icc a b) := by
  have hSmooth : ContDiffOn ℝ 1 v U := fun t ht => (hv t ht).contDiffWithinAt
  obtain ⟨L, hL⟩ := fderiv_bound_on_compact hK hKU hU hSmooth
  have hLip : LipschitzOnWith L v K := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => (hv x (hKU hx)).differentiableAt le_rfl) hL hConvex
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip)
    (fun t ht => (hX t ht).continuousWithinAt) (fun _ h => right_derivative hX h)
    (fun _ h => hXK ⟨h.1, h.2.le⟩)
    (fun t ht => (hY t ht).continuousWithinAt) (fun _ h => right_derivative hY h)
    (fun _ h => hYK ⟨h.1, h.2.le⟩) hXY

end Continuation

private theorem posSemidef_smul_real {M : Weight k k} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • M).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · change _ᴴ = _
    have hSym : Mᵀ = M := by simpa using hM.isHermitian.eq
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hSym]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.2 v)

private theorem posDef_of_identity_lower {M : Weight k k} {δ : ℝ} (hδ : 0 < δ)
    (hM : (M - δ • (1 : Weight k k)).PosSemidef) : M.PosDef := by
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hM
    (posDef_smul_real (Matrix.PosDef.one : (1 : Weight k k).PosDef) hδ)

private theorem exists_identity_lower {M : Weight k k} (hM : M.PosDef) :
    ∃ δ > (0 : ℝ), (M - δ • (1 : Weight k k)).PosSemidef := by
  let e := hM.isHermitian.eigenvalues
  let c := 1 + ∑ i, (e i)⁻¹
  let U : Weight k k := hM.isHermitian.eigenvectorUnitary
  let E := Matrix.diagonal e
  have he (i : Fin k) : 0 < e i := hM.eigenvalues_pos i
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (he i).le)
  have hSpec : M = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E, e] using hM.isHermitian.spectral_theorem
  have hU : U * star U = 1 := unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hDiag : (Matrix.diagonal (fun i => e i - c⁻¹)).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ?_
    have hi : (e i)⁻¹ ≤ c :=
      (Finset.single_le_sum (fun j _ => inv_nonneg.mpr (he j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    simpa only [inv_inv] using (inv_le_inv₀ hc (inv_pos.mpr (he i))).2 hi
  have hDiag_eq : Matrix.diagonal (fun i => e i - c⁻¹) = E - c⁻¹ • (1 : Weight k k) := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hPos := hDiag.mul_mul_conjTranspose_same U
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  rwa [hDiag_eq, ← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU, ← hSpec] at hPos

section NormEstimates

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private theorem norm_inverse_of_identity_lower {M : Weight k k} {δ : ℝ} (hδ : 0 < δ)
    (hM : (M - δ • (1 : Weight k k)).PosSemidef) : ‖M⁻¹‖ ≤ δ⁻¹ := by
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hPD := posDef_of_identity_lower hδ hM
  refine (Matrix.norm_le_iff hδinv).2 fun i j => ?_
  let u : Fin k → ℝ := M⁻¹ *ᵥ Pi.single j 1
  have hSolve : M *ᵥ u = Pi.single j 1 := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hPD.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hQuadratic := hM.2 u
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hSolve, star_trivial, dotProduct_single_one] at hQuadratic
  have hEntry (l : Fin k) : δ * u l ^ 2 ≤ u j := by
    have h := Finset.single_le_sum (fun z _ => sq_nonneg (u z)) (Finset.mem_univ l)
    exact (mul_le_mul_of_nonneg_left h hδ.le).trans (by
      simpa only [dotProduct, pow_two, sub_nonneg] using hQuadratic)
  have hj : u j ≤ δ⁻¹ := by
    by_cases h : 0 < u j
    · have hProd : (δ * u j) * u j ≤ 1 * u j := by nlinarith only [hEntry j]
      have hLe := (mul_le_mul_right h).mp hProd
      rw [← one_div]
      exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hLe)
    · exact (le_of_not_gt h).trans hδinv
  have hSq := mul_le_mul_of_nonneg_left ((hEntry i).trans hj) hδinv
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at hSq
  calc
    ‖M⁻¹ i j‖ = |u i| := by
      simp only [u, Matrix.mulVec_single_one, Matrix.transpose_apply, Real.norm_eq_abs]
    _ ≤ |δ⁻¹| := sq_le_sq.mp (by simpa only [pow_two] using hSq)
    _ = δ⁻¹ := abs_of_nonneg hδinv

private theorem matrix_mul_norm_bound {a b c : ℕ} (X : Weight a b) (Y : Weight b c) :
    ‖X * Y‖ ≤ (b : ℝ) * ‖X‖ * ‖Y‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l, ‖X i l * Y l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin b, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := l) X)
        (Matrix.norm_entry_le_entrywise_sup_norm (i := l) (j := j) Y) (norm_nonneg _) (norm_nonneg _)
    _ = (b : ℝ) * ‖X‖ * ‖Y‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem rhsW_norm_growth {L : ℝ} (A : Weight n n) (W : Weight k n)
    {M : Weight k k} (hInv : ‖M⁻¹‖ ≤ L) :
    ‖rhsW A W M‖ ≤ (2 * ((n : ℝ) * (k : ℝ) * L * ‖A‖ + 1)) * ‖W‖ := by
  have hFeed : ‖M⁻¹ * W * A‖ ≤ (n : ℝ) * ((k : ℝ) * L * ‖W‖) * ‖A‖ := by
    calc
      _ ≤ (n : ℝ) * ‖M⁻¹ * W‖ * ‖A‖ := matrix_mul_norm_bound _ _
      _ ≤ _ := by
        gcongr
        exact (matrix_mul_norm_bound _ _).trans (by gcongr)
  rw [rhsW, filters, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ 2 * (‖M⁻¹ * W * A‖ + ‖W‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ 2 * ((n : ℝ) * ((k : ℝ) * L * ‖W‖) * ‖A‖ + ‖W‖) := by gcongr
    _ = _ := by ring

private theorem rhsM_norm_growth {τ L B : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (A : Weight n n) {W : Weight k n} {M : Weight k k} (hInv : ‖M⁻¹‖ ≤ L) (hW : ‖W‖ ≤ B) :
    ‖rhsM τ A W M‖ ≤ τ⁻¹ * ‖M‖ + τ⁻¹ * ((k : ℝ)^2 * (n : ℝ)^2 * L^2 * B^2 * ‖A‖) := by
  let P := M⁻¹ * W * A * Wᵀ * M⁻¹
  have hWT : ‖Wᵀ‖ ≤ B := by simpa only [Matrix.norm_transpose] using hW
  have hP : ‖P‖ ≤ (k : ℝ)^2 * (n : ℝ)^2 * L^2 * B^2 * ‖A‖ := by
    calc
      ‖P‖ ≤ (k : ℝ) * ((n : ℝ) * ((n : ℝ) * ((k : ℝ) * L * B) * ‖A‖) * B) * L := by
        calc
          _ ≤ (k : ℝ) * ‖M⁻¹ * W * A * Wᵀ‖ * ‖M⁻¹‖ := matrix_mul_norm_bound _ _
          _ ≤ _ := by
            gcongr
            apply (matrix_mul_norm_bound _ _).trans
            gcongr
            apply (matrix_mul_norm_bound _ _).trans
            gcongr
            exact (matrix_mul_norm_bound _ _).trans (by gcongr)
      _ = _ := by ring
  rw [rhsM, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le)]
  calc
    _ ≤ τ⁻¹ * (‖P‖ + ‖M‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hτ.le)
    _ ≤ τ⁻¹ * ((k : ℝ)^2 * (n : ℝ)^2 * L^2 * B^2 * ‖A‖ + ‖M‖) := by gcongr
    _ = _ := by ring

private theorem exists_finite_time_bounds {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) (x₀ : InitialCoordinates k n) (h₀ : (symOf x₀.2).PosDef)
    (T : ℝ) :
    ∃ δ > (0 : ℝ), ∃ R : ℝ, 0 ≤ R ∧
      ∀ b ∈ Icc 0 T, ∀ x : ℝ → InitialCoordinates k n,
        x 0 = x₀ → CoordinateSolutionOn τ A x 0 b →
        ∀ t ∈ Icc 0 b, ‖x t‖ ≤ R ∧ (symOf (x t).2 - δ • (1 : Weight k k)).PosSemidef := by
  obtain ⟨a, ha, hInitMargin⟩ := exists_identity_lower h₀
  let δ := Real.exp (-(τ⁻¹ * T)) * a
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) ha
  let L := δ⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr hδ.le
  let K := 2 * ((n : ℝ) * (k : ℝ) * L * ‖A‖ + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let W₀ : Weight k n := Matrix.of x₀.1
  let M₀ : Weight k k := symOf x₀.2
  let BW := ‖W₀‖ * Real.exp (K * T)
  have hBW : 0 ≤ BW := by dsimp only [BW]; positivity
  let C := τ⁻¹ * ((k : ℝ)^2 * (n : ℝ)^2 * L^2 * BW^2 * ‖A‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let BM := gronwallBound ‖M₀‖ τ⁻¹ C T
  refine ⟨δ, hδ, max BW BM, hBW.trans (le_max_left _ _), ?_⟩
  intro b hb x hInit hSol
  let W : ℝ → Weight k n := fun u => Matrix.of (x u).1
  let M : ℝ → Weight k k := fun u => symOf (x u).2
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hWInit : W 0 = W₀ := by simp only [W, W₀, hInit]
  have hMInit : M 0 = M₀ := by simp only [M, M₀, hInit]
  have hMargin (t : ℝ) (ht : t ∈ Icc 0 b) : (M t - δ • (1 : Weight k k)).PosSemidef := by
    let c := Real.exp (-(τ⁻¹ * t))
    have hc : 0 ≤ c := (Real.exp_pos _).le
    have hComp : (M t - c • M₀).PosSemidef := by
      simpa only [M, M₀, c, sub_zero, hInit] using hSol.lateral_comparison hτ hA ht
    have hScalar : δ ≤ c * a := by
      apply mul_le_mul_of_nonneg_right _ ha.le
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (ht.2.trans hb.2) (inv_nonneg.mpr hτ.le)))
    have hIdentity : M t - δ • (1 : Weight k k) =
        (M t - c • M₀) + c • (M₀ - a • (1 : Weight k k)) + (c * a - δ) • (1 : Weight k k) := by
      rw [smul_sub, smul_smul]
      module
    rw [hIdentity]
    exact (hComp.add (posSemidef_smul_real hInitMargin hc)).add
      (posSemidef_smul_real Matrix.PosSemidef.one (sub_nonneg.mpr hScalar))
  have hInv (t : ℝ) (ht : t ∈ Icc 0 b) : ‖(M t)⁻¹‖ ≤ L :=
    norm_inverse_of_identity_lower hδ (hMargin t ht)
  have hDW (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt W (rhsW A (W t) (M t)) (Icc 0 b) t := by
    change HasDerivWithinAt (fun u i j => W u i j) (fun i j => rhsW A (W t) (M t) i j) (Icc 0 b) t
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    exact ((hasDerivWithinAt_coordinateField_iff τ hAs x (Icc 0 b) t).mp (hSol t ht)).1 i j
  have hDM (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt M (rhsM τ A (W t) (M t)) (Icc 0 b) t := by
    change HasDerivWithinAt (fun u i j => M u i j) (fun i j => rhsM τ A (W t) (M t) i j) (Icc 0 b) t
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    exact ((hasDerivWithinAt_coordinateField_iff τ hAs x (Icc 0 b) t).mp (hSol t ht)).2 i j
  have hWBound (t : ℝ) (ht : t ∈ Icc 0 b) : ‖W t‖ ≤ BW := by
    have hGrowth (u : ℝ) (hu : u ∈ Ico 0 b) : ‖rhsW A (W u) (M u)‖ ≤ K * ‖W u‖ + 0 := by
      simpa only [K, add_zero] using rhsW_norm_growth A (W u) (hInv u ⟨hu.1, hu.2.le⟩)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u hu => (hDW u hu).continuousWithinAt)
      (fun u hu => (hDW u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici hu))
      (show ‖W 0‖ ≤ ‖W₀‖ by rw [hWInit]) hGrowth t ht
    rw [gronwallBound_ε0, sub_zero] at hG
    exact hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hb.2) hK)) (norm_nonneg _))
  have hMBound (t : ℝ) (ht : t ∈ Icc 0 b) : ‖M t‖ ≤ BM := by
    have hGrowth (u : ℝ) (hu : u ∈ Ico 0 b) : ‖rhsM τ A (W u) (M u)‖ ≤ τ⁻¹ * ‖M u‖ + C :=
      rhsM_norm_growth hτ hL hBW A (hInv u ⟨hu.1, hu.2.le⟩) (hWBound u ⟨hu.1, hu.2.le⟩)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u hu => (hDM u hu).continuousWithinAt)
      (fun u hu => (hDM u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici hu))
      (show ‖M 0‖ ≤ ‖M₀‖ by rw [hMInit]) hGrowth t ht
    apply hG.trans
    have hExp : Real.exp (τ⁻¹ * t) ≤ Real.exp (τ⁻¹ * T) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hb.2) (inv_nonneg.mpr hτ.le))
    simp only [BM, gronwallBound_of_K_ne_0 (inv_ne_zero hτ.ne'), sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left hExp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hExp _) (div_nonneg hC (inv_nonneg.mpr hτ.le)))
  intro t ht
  refine ⟨?_, hMargin t ht⟩
  rw [Prod.norm_def]
  refine max_le_max (hWBound t ht) ?_
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg (M t)).trans (hMBound t ht))).2
  intro ij
  have hEntry : ‖M t ij.1.1 ij.1.2‖ ≤ ‖M t‖ := Matrix.norm_entry_le_entrywise_sup_norm _
  simpa only [M, symOf, Matrix.of_apply, dif_pos ij.2] using hEntry.trans (hMBound t ht)

end NormEstimates

private def coordinateTube (k n : ℕ) (δ R : ℝ) : Set (InitialCoordinates k n) :=
  closedBall 0 R ∩ {x | (symOf x.2 - δ • (1 : Weight k k)).PosSemidef}

private def coordinateDomain (k n : ℕ) : Set (InitialCoordinates k n) :=
  {x | (symOf x.2).det ≠ 0}

private theorem continuous_coordinate_lateral (k n : ℕ) :
    Continuous (fun x : InitialCoordinates k n => symOf x.2) :=
  continuous_matrix fun i j => (contDiff_symOf_entries i j).continuous.comp continuous_snd

private theorem isOpen_coordinateDomain (k n : ℕ) : IsOpen (coordinateDomain k n) :=
  isOpen_ne_fun (continuous_coordinate_lateral k n).matrix_det continuous_const

private theorem coordinateTube_subset_domain {δ R : ℝ} (hδ : 0 < δ) :
    coordinateTube k n δ R ⊆ coordinateDomain k n :=
  fun _ hx => (posDef_of_identity_lower hδ hx.2).det_pos.ne'

private theorem isCompact_coordinateTube (k n : ℕ) (δ R : ℝ) :
    IsCompact (coordinateTube k n δ R) := by
  apply (isCompact_closedBall _ _).inter_right
  let L (x : InitialCoordinates k n) := symOf x.2 - δ • (1 : Weight k k)
  change IsClosed {x | (L x).PosSemidef}
  have hL (x : InitialCoordinates k n) : (L x).IsHermitian := by
    change (L x)ᴴ = L x
    simp only [L, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, (symOf_isSymm x.2).eq]
  have hLcont : Continuous L := (continuous_coordinate_lateral k n).sub continuous_const
  have hSet : {x | (L x).PosSemidef} =
      ⋂ v : Fin k → ℝ, {x | 0 ≤ dotProduct (star v) (L x *ᵥ v)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, Matrix.PosSemidef, hL x, true_and]
  rw [hSet]
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  exact continuous_const.matrix_dotProduct (hLcont.matrix_mulVec continuous_const)

private theorem convex_coordinateTube (k n : ℕ) (δ R : ℝ) : Convex ℝ (coordinateTube k n δ R) := by
  apply (convex_closedBall _ _).inter
  intro x hx y hy a b ha hb hab
  have hLateral : symOf ((a • x + b • y).2) = a • symOf x.2 + b • symOf y.2 := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
  let C := δ • (1 : Weight k k)
  have hConstant : a • C + b • C = C := by rw [← add_smul, hab, one_smul]
  change (symOf ((a • x + b • y).2) - C).PosSemidef
  rw [hLateral]
  have hShift : a • symOf x.2 + b • symOf y.2 - C =
      a • (symOf x.2 - C) + b • (symOf y.2 - C) := by
    calc
      _ = (a • symOf x.2 + b • symOf y.2) - (a • C + b • C) := by rw [hConstant]
      _ = _ := by rw [smul_sub, smul_sub]; abel
  rw [hShift]
  exact (posSemidef_smul_real hx ha).add (posSemidef_smul_real hy hb)

/-- The forward coordinate solution exists on any prescribed finite horizon. -/
theorem exists_coordinateSolutionOn_Icc {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) (x₀ : InitialCoordinates k n) (h₀ : (symOf x₀.2).PosDef)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → InitialCoordinates k n, x 0 = x₀ ∧ CoordinateSolutionOn τ A x 0 T ∧
      ∀ t ∈ Icc 0 T, (symOf (x t).2).PosDef := by
  obtain ⟨δ, hδ, R, _, hBound⟩ := exists_finite_time_bounds hτ hA x₀ h₀ T
  obtain ⟨x, hInit, hSol⟩ := finite_existence_of_compact_bound (v := coordinateField τ A)
    (isCompact_coordinateTube k n δ R) (coordinateTube_subset_domain hδ) (isOpen_coordinateDomain k n)
    (fun y hy => contDiffAt_coordinateField τ A y hy) x₀ hT (fun b hb y hy hY => by
      obtain ⟨hR, hM⟩ := hBound b hb y hy hY b ⟨hb.1, le_rfl⟩
      exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hR, hM⟩)
  exact ⟨x, hInit, hSol, fun t ht => CoordinateSolutionOn.posDef hτ hA hSol (hInit.symm ▸ h₀) ht⟩

/-- Coordinate solutions with the same admissible initial value agree on their common
forward interval. -/
theorem CoordinateSolutionOn.eqOn {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    {x y : ℝ → InitialCoordinates k n} {T : ℝ} (hT : 0 ≤ T)
    (hX : CoordinateSolutionOn τ A x 0 T) (hY : CoordinateSolutionOn τ A y 0 T)
    (hInit : x 0 = y 0) (h₀ : (symOf (x 0).2).PosDef) : EqOn x y (Icc 0 T) := by
  obtain ⟨δ, hδ, R, _, hBound⟩ := exists_finite_time_bounds hτ hA (x 0) h₀ T
  have hIn (f : ℝ → InitialCoordinates k n) (hf : f 0 = x 0)
      (hSol : CoordinateSolutionOn τ A f 0 T) : MapsTo f (Icc 0 T) (coordinateTube k n δ R) := by
    intro t ht
    obtain ⟨hR, hM⟩ := hBound T ⟨hT, le_rfl⟩ f hf hSol t ht
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hR, hM⟩
  exact unique_on_compact_convex (isCompact_coordinateTube k n δ R) (convex_coordinateTube k n δ R)
    (coordinateTube_subset_domain hδ) (isOpen_coordinateDomain k n)
    (fun z hz => contDiffAt_coordinateField τ A z hz) hX hY (hIn x rfl hX) (hIn y hInit.symm hY) hInit

private theorem exists_global_coordinate_solution {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) (x₀ : InitialCoordinates k n) (h₀ : (symOf x₀.2).PosDef) :
    ∃ x : ℝ → InitialCoordinates k n, x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ),
      (symOf (x t).2).PosDef ∧ HasDerivWithinAt x (coordinateField τ A (x t)) (Ici 0) t := by
  classical
  choose x hInit hSolve hPos using fun N : ℕ =>
    exists_coordinateSolutionOn_Icc hτ hA x₀ h₀ (show 0 ≤ (N : ℝ) by positivity)
  let f (t : ℝ) := x (Nat.ceil t) t
  have hAgree (N : ℕ) : EqOn f (x N) (Icc 0 (N : ℝ)) := by
    intro t ht
    let m := Nat.ceil t
    have hmN : m ≤ N := Nat.ceil_le.mpr ht.2
    have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hRestrict : CoordinateSolutionOn τ A (x N) 0 (m : ℝ) := fun u hu =>
      (hSolve N u ⟨hu.1, hu.2.trans hmN'⟩).mono (Icc_subset_Icc_right hmN')
    exact (hSolve m).eqOn hτ hA (Nat.cast_nonneg _) hRestrict
      ((hInit m).trans (hInit N).symm) ((hInit m).symm ▸ h₀) ⟨ht.1, Nat.le_ceil t⟩
  refine ⟨f, hInit _, ?_⟩
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have htN : t ∈ Icc 0 (N : ℝ) := ⟨ht, hN.le⟩
  have heq := hAgree N htN
  refine ⟨heq.symm ▸ hPos N t htN, ?_⟩
  rw [heq]
  apply ((hSolve N t htN).congr_of_mem (fun _ hu => hAgree N hu) htN).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin.mpr ⟨Iio (N : ℝ), isOpen_Iio, hN, fun _ hu => ⟨hu.2, hu.1.le⟩⟩

/-- For every positive timescale and positive semidefinite covariance, every admissible
initialization has a global solution that is unique on the nonnegative time axis. -/
theorem globalExistenceAndUniqueness {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) (k : ℕ) : GlobalExistenceAndUniqueness k τ A := by
  intro x₀ h₀
  obtain ⟨x, hInit, hX⟩ := exists_global_coordinate_solution hτ hA x₀ h₀
  let W : ℝ → Weight k n := fun t => Matrix.of (x t).1
  let M : ℝ → Weight k k := fun t => symOf (x t).2
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  refine ⟨W, M, ?_, by simp only [W, hInit], by simp only [M, hInit], ?_⟩
  · intro t ht
    exact ⟨(hX t ht).1, (hasDerivWithinAt_coordinateField_iff τ hAs x (Ici 0) t).mp (hX t ht).2⟩
  · intro U N hY hU hN t ht
    let y (u : ℝ) : InitialCoordinates k n :=
      (fun i j => U u i j, fun ij => N u ij.1.1 ij.1.2)
    have hDecode (u : ℝ) (hu : 0 ≤ u) : symOf (y u).2 = N u :=
      symOf_restrict_upper (by simpa using (hY u hu).1.isHermitian.eq)
    have hInitY : y 0 = x₀ := by
      apply Prod.ext
      · change (fun i j => U 0 i j) = x₀.1
        rw [hU]
        rfl
      · funext ij
        change N 0 ij.1.1 ij.1.2 = x₀.2 ij
        simp only [hN, symOf, Matrix.of_apply, dif_pos ij.2]
    have hy : CoordinateSolutionOn τ A y 0 t := by
      intro u hu
      obtain ⟨_, hW', hM'⟩ := hY u hu.1
      refine (hasDerivWithinAt_coordinateField_iff τ hAs y (Icc 0 t) u).mpr ⟨?_, ?_⟩
      · intro i j
        rw [hDecode u hu.1]
        exact (hW' i j).mono Icc_subset_Ici_self
      · intro i j
        rw [hDecode u hu.1]
        exact ((hM' i j).mono Icc_subset_Ici_self).congr_of_mem
          (fun s hs => congrArg (fun P : Weight k k => P i j) (hDecode s hs.1)) hu
    have hx : CoordinateSolutionOn τ A x 0 t := fun u hu =>
      (hX u hu.1).2.mono Icc_subset_Ici_self
    have hAgree := hx.eqOn hτ hA ht hy (hInit.trans hInitY.symm) (hInit.symm ▸ h₀)
      ⟨ht, le_rfl⟩
    apply Prod.ext
    · exact congrArg (fun z : InitialCoordinates k n => Matrix.of z.1) hAgree.symm
    · rw [← hDecode t ht]
      exact congrArg (fun z : InitialCoordinates k n => symOf z.2) hAgree.symm

end HebbianPCA
