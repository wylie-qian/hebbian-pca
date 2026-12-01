import HebbianPCA.Model
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-! Polynomial equations for the scaled inverse and the covariance-weighted filters. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- Original time as a function of the rescaled time `u = exp (t / τ)`. -/
noncomputable def originalTime (τ u : ℝ) : ℝ := τ * Real.log u

theorem originalTime_exp {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    originalTime τ (Real.exp (t / τ)) = t := by
  rw [originalTime, Real.log_exp, mul_comm τ, div_mul_cancel₀ _ hτ]

theorem exp_originalTime {τ : ℝ} (hτ : τ ≠ 0) {u : ℝ} (hu : 0 < u) :
    Real.exp (originalTime τ u / τ) = u := by
  rw [originalTime, mul_comm τ, mul_div_cancel_right₀ _ hτ, Real.exp_log hu]

/-- The inverse of the lateral weights multiplied by `1 / u`. -/
noncomputable def scaledInverse (τ : ℝ) (M : ℝ → Weight k k) (u : ℝ) : Weight k k :=
  u⁻¹ • (M (originalTime τ u))⁻¹

/-- The filters weighted by a symmetric square root of the input covariance. -/
noncomputable def weightedFilters (τ : ℝ) (C : Weight n n) (W : ℝ → Weight k n)
    (M : ℝ → Weight k k) (u : ℝ) : Weight k n :=
  filters (W (originalTime τ u)) (M (originalTime τ u)) * C

private theorem hasDerivWithinAt_matrix_mul {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)

private theorem differentiableWithinAt_det {X : ℝ → Weight k k} {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, DifferentiableWithinAt ℝ (fun u => X u i j) s t) :
    DifferentiableWithinAt ℝ (fun u => (X u).det) s t := by
  simp only [Matrix.det_apply']
  refine DifferentiableWithinAt.sum fun σ _ => ?_
  exact (DifferentiableWithinAt.finset_prod fun i _ => hX (σ i) i).const_mul _

private theorem hasDerivWithinAt_matrix_inv {X : ℝ → Weight k k} {X' : Weight k k}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (huniq : UniqueDiffWithinAt ℝ s t)
    (hunit : ∀ u ∈ s, IsUnit (X u).det)
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (i j : Fin k) : HasDerivWithinAt (fun u => (X u)⁻¹ i j)
      ((-(X t)⁻¹ * X' * (X t)⁻¹) i j) s t := by
  have hdet := differentiableWithinAt_det fun i j => (hX i j).differentiableWithinAt
  have hadj (a b : Fin k) : DifferentiableWithinAt ℝ (fun u => (X u).adjugate a b) s t := by
    simp only [Matrix.adjugate_apply]
    apply differentiableWithinAt_det
    intro l m
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableWithinAt_const _
    · exact (hX l m).differentiableWithinAt
  have hd (a b : Fin k) : DifferentiableWithinAt ℝ (fun u => (X u)⁻¹ a b) s t := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hdet.inv (isUnit_iff_ne_zero.mp (hunit t ht))).mul (hadj a b)
  let Y' : Weight k k := Matrix.of fun a b => derivWithin (fun u => (X u)⁻¹ a b) s t
  have hY (a b : Fin k) : HasDerivWithinAt (fun u => (X u)⁻¹ a b) (Y' a b) s t :=
    (hd a b).hasDerivWithinAt
  have hzero : X' * (X t)⁻¹ + X t * Y' = 0 := by
    ext a b
    have hconst : HasDerivWithinAt (fun u => (X u * (X u)⁻¹) a b) 0 s t :=
      (hasDerivWithinAt_const t s ((1 : Weight k k) a b)).congr_of_mem
        (fun u hu => by rw [Matrix.mul_nonsing_inv _ (hunit u hu)]) ht
    exact ((hasDerivWithinAt_matrix_mul hX hY a b).derivWithin huniq).symm.trans
      (hconst.derivWithin huniq)
  have hvalue : Y' = -(X t)⁻¹ * X' * (X t)⁻¹ := by
    have hleft := congrArg (fun H : Weight k k => (X t)⁻¹ * H) hzero
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (hunit t ht), Matrix.one_mul] at hleft
    simpa only [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right hleft
  rw [← hvalue]
  exact hY i j

private theorem mapsTo_originalTime {τ : ℝ} (hτ : 0 ≤ τ) :
    MapsTo (originalTime τ) (Ici 1) (Ici 0) :=
  fun _ hu => mul_nonneg hτ (Real.log_nonneg hu)

/-- After rescaling time, the equations for `K = M⁻¹ / u` and `G = M⁻¹ W C`
are polynomial in `K`, `G`, and `1 / u`, where `C` is a symmetric square root of `A`. -/
theorem IsSolution.hasDerivWithinAt_compactification {τ : ℝ} (hτ : 0 < τ)
    {A C : Weight n n} (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M
    let G := weightedFilters τ C W M
    (∀ i j, HasDerivWithinAt (fun s => K s i j)
      ((-(K u * G u * (G u)ᵀ * K u)) i j) (Ici 1) u) ∧
    (∀ i j, HasDerivWithinAt (fun s => G s i j)
      ((K u * G u * ((2 * τ) • A - (G u)ᵀ * G u) + ((1 - 2 * τ) * u⁻¹) • G u) i j)
      (Ici 1) u) := by
  let X := W ∘ originalTime τ
  let L := M ∘ originalTime τ
  let N := (L u)⁻¹
  let F := N * X u
  let G := F * C
  let K := u⁻¹ • N
  let P := G * Gᵀ
  let dL := u⁻¹ • (P - L u)
  let dX := (2 * τ * u⁻¹) • (F * A - X u)
  let dN := -N * dL * N
  have htime := mapsTo_originalTime hτ.le
  have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
  have htime' : HasDerivWithinAt (originalTime τ) (τ * u⁻¹) (Ici 1) u :=
    ((Real.hasDerivAt_log hu0).const_mul τ).hasDerivWithinAt
  obtain ⟨hPos, hX', hL'⟩ := h (originalTime τ u) (htime hu)
  have hNs : Nᵀ = N := by simpa using hPos.inv.isHermitian.eq
  have hP : N * X u * A * (X u)ᵀ * N = P := by
    rw [← hC]
    simp only [P, G, F, Matrix.transpose_mul, hCs.eq, hNs, Matrix.mul_assoc]
  have hX (i : Fin k) (j : Fin n) : HasDerivWithinAt (fun s => X s i j) (dX i j) (Ici 1) u := by
    have hd := (hX' i j).scomp u htime' htime
    change HasDerivWithinAt (fun s => X s i j)
      (((τ * u⁻¹) • rhsW A (X u) (L u)) i j) (Ici 1) u at hd
    have hc : (τ * u⁻¹) * 2 = 2 * τ * u⁻¹ := by ac_rfl
    simpa only [rhsW, filters, dX, F, N, smul_smul, hc] using hd
  have hL (i j : Fin k) : HasDerivWithinAt (fun s => L s i j) (dL i j) (Ici 1) u := by
    have hd := (hL' i j).scomp u htime' htime
    change HasDerivWithinAt (fun s => L s i j)
      (((τ * u⁻¹) • rhsM τ A (X u) (L u)) i j) (Ici 1) u at hd
    have hc : (τ * u⁻¹) * τ⁻¹ = u⁻¹ := by
      rw [mul_comm τ, mul_assoc, mul_inv_cancel₀ hτ.ne', mul_one]
    simpa only [rhsM, dL, ← show N = (L u)⁻¹ from rfl, hP, smul_smul, hc] using hd
  have hN (i j : Fin k) : HasDerivWithinAt (fun s => (L s)⁻¹ i j) (dN i j) (Ici 1) u :=
    hasDerivWithinAt_matrix_inv hu (uniqueDiffOn_Ici 1 u hu)
      (fun s hs => (h (originalTime τ s) (htime hs)).1.det_pos.ne'.isUnit) hL i j
  have hN_mul : N * L u = 1 := Matrix.nonsing_inv_mul _ hPos.det_pos.ne'.isUnit
  have hN_value : dN = (-u⁻¹) • (N * P * N - N) := by
    simp only [dN, dL, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, hN_mul, Matrix.one_mul, neg_smul]
    module
  have hK_value : (-(u ^ 2)⁻¹) • N + u⁻¹ • dN = -(K * G * Gᵀ * K) := by
    rw [hN_value]
    simp only [K, P, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
      Matrix.mul_assoc, ← neg_smul, inv_pow, pow_two]
    module
  have hF_value : dN * X u + N * dX =
      (2 * τ) • (K * F * A) - K * P * F + ((1 - 2 * τ) * u⁻¹) • F := by
    rw [hN_value]
    simp only [dX, K, F, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, smul_smul, mul_assoc]
    module
  have hAC : A * C = C * A := by rw [← hC, Matrix.mul_assoc]
  have hG_value : (dN * X u + N * dX) * C =
      K * G * ((2 * τ) • A - Gᵀ * G) + ((1 - 2 * τ) * u⁻¹) • G := by
    rw [hF_value]
    simp only [P, G, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_assoc, hAC]
  constructor
  · intro i j
    change HasDerivWithinAt (fun s => (s⁻¹ • (L s)⁻¹ : Weight k k) i j)
      ((-(K * G * Gᵀ * K)) i j) (Ici 1) u
    rw [← hK_value]
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (hasDerivWithinAt_inv hu0 _).mul (hN i j)
  · intro i j
    change HasDerivWithinAt (fun s => ((L s)⁻¹ * X s * C) i j)
      ((K * G * ((2 * τ) • A - Gᵀ * G) + ((1 - 2 * τ) * u⁻¹) • G) i j) (Ici 1) u
    rw [← hG_value]
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivWithinAt_matrix_mul (Y' := (0 : Weight n n)) (hasDerivWithinAt_matrix_mul hN hX)
        (fun i j => hasDerivWithinAt_const u (Ici 1) (C i j)) i j

/-- The reciprocal time variable supplies the third polynomial equation. -/
theorem hasDerivWithinAt_reciprocalTime {u : ℝ} (hu : 1 ≤ u) :
    HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(u⁻¹) ^ 2) (Ici 1) u := by
  simpa only [inv_pow] using hasDerivWithinAt_inv (lt_of_lt_of_le zero_lt_one hu).ne' (Ici 1)

/-- The standard positive semidefinite square root supplies the symmetric factor in the new ODE. -/
theorem covariance_sqrt_factor {A : Weight n n} (hA : A.PosSemidef) :
    hA.sqrt.IsSymm ∧ hA.sqrt * hA.sqrt = A := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.posSemidef_sqrt.1.eq
  · simpa only [pow_two] using hA.sq_sqrt

theorem IsSolution.scaledInverse_isSymm {τ : ℝ} (hτ : 0 ≤ τ) {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) : (scaledInverse τ M u).IsSymm := by
  have hM := (h (originalTime τ u) (mapsTo_originalTime hτ hu)).1
  have hInv : ((M (originalTime τ u))⁻¹).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  exact hInv.smul _

theorem IsSolution.scaledInverse_posDef {τ : ℝ} (hτ : 0 ≤ τ) {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) : (scaledInverse τ M u).PosDef := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (h.scaledInverse_isSymm hτ hu).eq
  · intro v hv
    have hM := (h (originalTime τ u) (mapsTo_originalTime hτ hu)).1
    simp only [scaledInverse, Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hu)) (hM.inv.2 v hv)

theorem IsSolution.scaledInverse_mul_lateral {τ : ℝ} (hτ : 0 ≤ τ) {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) : scaledInverse τ M u * M (originalTime τ u) = u⁻¹ • 1 := by
  have hM := (h (originalTime τ u) (mapsTo_originalTime hτ hu)).1
  rw [scaledInverse, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit]

private theorem scaledInverse_gram {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    K * G * Gᵀ * K = (K * G) * (K * G)ᵀ := by
  rw [Matrix.transpose_mul, hK.eq, Matrix.mul_assoc (K * G) Gᵀ K]

/-- The negative of `K'` in the rescaled time is a Gram matrix. -/
theorem scaledInverse_gram_posSemidef {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    (K * G * Gᵀ * K).PosSemidef := by
  rw [scaledInverse_gram hK G]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (K * G)

/-- The trace dissipation is exactly the squared Frobenius norm of `K * G`. -/
theorem trace_scaledInverse_rhs {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    Matrix.trace (-(K * G * Gᵀ * K)) = -∑ i, ∑ j, ((K * G) i j) ^ 2 := by
  rw [Matrix.trace_neg, scaledInverse_gram hK G]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- The rescaled inverse obeys the trace decay identity along every solution. -/
theorem IsSolution.hasDerivWithinAt_trace_scaledInverse {τ : ℝ} (hτ : 0 < τ)
    {A C : Weight n n} (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M
    let G := weightedFilters τ C W M
    HasDerivWithinAt (fun s => Matrix.trace (K s)) (-∑ i, ∑ j, ((K u * G u) i j) ^ 2)
      (Ici 1) u := by
  dsimp only
  rw [← trace_scaledInverse_rhs (h.scaledInverse_isSymm hτ.le hu) (weightedFilters τ C W M u)]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (h.hasDerivWithinAt_compactification hτ hC hCs hu).1 i i

private theorem hasDerivWithinAt_quadratic {K : ℝ → Weight k k} {J : Weight k k}
    {s : Set ℝ} {t : ℝ} (hK : ∀ i j, HasDerivWithinAt (fun u => K u i j) (J i j) s t)
    (v : Fin k → ℝ) :
    HasDerivWithinAt (fun u => dotProduct v (K u *ᵥ v)) (dotProduct v (J *ᵥ v)) s t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ => (hK i j).mul_const (v j)).const_mul (v i)

/-- The scaled inverse decreases in the positive semidefinite order on `[1, ∞)`. -/
theorem IsSolution.scaledInverse_decreasing {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {u₁ u₂ : ℝ} (h₁ : 1 ≤ u₁) (h₁₂ : u₁ ≤ u₂) :
    (scaledInverse τ M u₁ - scaledInverse τ M u₂).PosSemidef := by
  let K := scaledInverse τ M
  let G := weightedFilters τ hA.sqrt W M
  obtain ⟨hCs, hC⟩ := covariance_sqrt_factor hA
  have hK (u : ℝ) (hu : 1 ≤ u) : (K u).IsSymm := h.scaledInverse_isSymm hτ.le hu
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((hK u₁ h₁).sub (hK u₂ (h₁.trans h₁₂))).eq
  · intro v
    let f := fun u => dotProduct v (K u *ᵥ v)
    let f' := fun u => dotProduct v ((-(K u * G u * (G u)ᵀ * K u)) *ᵥ v)
    have hd (u : ℝ) (hu : u ∈ Ici (1 : ℝ)) : HasDerivWithinAt f (f' u) (Ici 1) u :=
      hasDerivWithinAt_quadratic (h.hasDerivWithinAt_compactification hτ hC hCs hu).1 v
    have hn (u : ℝ) (hu : u ∈ Ici (1 : ℝ)) : f' u ≤ 0 := by
      simpa only [f', Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
        neg_nonpos.mpr ((scaledInverse_gram_posSemidef (hK u hu) (G u)).2 v)
    have ha : AntitoneOn f (Ici 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
      (fun u hu => hn u (interior_subset hu))
    simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial, f, K] using
      ha h₁ (h₁.trans h₁₂) h₁₂

private theorem entry_from_quadratic {K : Weight k k} (hK : K.IsSymm) (i j : Fin k) :
    let e : Fin k → Fin k → ℝ := fun a => Pi.single a 1
    let Q : (Fin k → ℝ) → ℝ := fun v => dotProduct v (K *ᵥ v)
    K i j = (Q (e i + e j) - Q (e i) - Q (e j)) / 2 := by
  have hji : K j i = K i j := congrArg (fun X : Weight k k => X i j) hK.eq
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.transpose_apply, hji]
  ring

/-- The scaled inverse has a positive semidefinite limit, below its value at every rescaled time. -/
theorem IsSolution.scaledInverse_tendsto {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ Klimit : Weight k k, Klimit.PosSemidef ∧ Tendsto (scaledInverse τ M) atTop (𝓝 Klimit) ∧
      ∀ u : ℝ, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef := by
  let K := scaledInverse τ M
  let Q (v : Fin k → ℝ) (u : ℝ) := dotProduct v (K u *ᵥ v)
  let Q₁ (v : Fin k → ℝ) (u : ℝ) := Q v (max 1 u)
  let Qlimit (v : Fin k → ℝ) := ⨅ u : ℝ, Q₁ v u
  have hQ_le (v : Fin k → ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Q v b ≤ Q v a := by
    simpa only [Q, K, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
      (h.scaledInverse_decreasing hτ hA ha hab).2 v
  have hQ_nonneg (v : Fin k → ℝ) {u : ℝ} (hu : 1 ≤ u) : 0 ≤ Q v u := by
    simpa only [Q, K, star_trivial] using (h.scaledInverse_posDef hτ.le hu).posSemidef.2 v
  have hQ_limit (v : Fin k → ℝ) : Tendsto (Q v) atTop (𝓝 (Qlimit v)) := by
    have ha : Antitone (Q₁ v) := fun a b hab =>
      hQ_le v (le_max_left 1 a) (max_le_max le_rfl hab)
    have hb : BddBelow (range (Q₁ v)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hQ_nonneg v (le_max_left 1 u)
    refine (tendsto_atTop_ciInf ha hb).congr' ?_
    exact (eventually_ge_atTop (1 : ℝ)).mono fun u hu => by simp only [Q₁, max_eq_right hu]
  let e : Fin k → Fin k → ℝ := fun i => Pi.single i 1
  let Klimit : Weight k k := Matrix.of fun i j =>
    (Qlimit (e i + e j) - Qlimit (e i) - Qlimit (e j)) / 2
  have hentry (i j : Fin k) : Tendsto (fun u => K u i j) atTop (𝓝 (Klimit i j)) := by
    refine ((((hQ_limit (e i + e j)).sub (hQ_limit (e i))).sub (hQ_limit (e j))).div_const 2).congr' ?_
    exact (eventually_ge_atTop (1 : ℝ)).mono fun u hu =>
      (entry_from_quadratic (h.scaledInverse_isSymm hτ.le hu) i j).symm
  have hK_limit : Tendsto K atTop (𝓝 Klimit) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hentry i)
  have hKlimit_symm : Klimit.IsSymm := by
    ext i j
    have hev : (fun u => K u j i) =ᶠ[atTop] (fun u => K u i j) :=
      (eventually_ge_atTop (1 : ℝ)).mono fun u hu =>
        congrArg (fun X : Weight k k => X i j) (h.scaledInverse_isSymm hτ.le hu).eq
    exact tendsto_nhds_unique ((hentry j i).congr' hev) (hentry i j)
  have hquad_limit (v : Fin k → ℝ) :
      Tendsto (Q v) atTop (𝓝 (dotProduct v (Klimit *ᵥ v))) := by
    have hc : Continuous (fun X : Weight k k => dotProduct v (X *ᵥ v)) :=
      continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (hc.tendsto Klimit).comp hK_limit
  refine ⟨Klimit, ⟨?_, ?_⟩, hK_limit, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hKlimit_symm.eq
  · intro v
    simpa only [star_trivial] using ge_of_tendsto (hquad_limit v)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hu => hQ_nonneg v hu)
  · intro u hu
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((h.scaledInverse_isSymm hτ.le hu).sub hKlimit_symm).eq
    · intro v
      have hle := le_of_tendsto (hquad_limit v)
        ((eventually_ge_atTop u).mono fun _ hx => hQ_le v hu hx)
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, K, Q] using hle

end HebbianPCA
