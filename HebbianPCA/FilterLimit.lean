import HebbianPCA.Compression
import HebbianPCA.FilterBounds
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Vanishing of the filters in the range of the limiting scaled inverse. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

theorem entry_sq_le_frobenius_sq {a b : ℕ} (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 := by
  have h : X i j ^ 2 ≤ ∑ m, X i m ^ 2 :=
    Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m))
    (Finset.mem_univ i))

private theorem entry_abs_le_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∑ i, ∑ j, X i j ^ 2 ≤ B) (i : Fin a) (j : Fin b) : |X i j| ≤ B + 1 := by
  have hsq := (entry_sq_le_frobenius_sq X i j).trans hX
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hsq, hB, sq_nonneg B]

private theorem boundedUnder_matrix_entry {a b : ℕ} {G : ℝ → Weight a b} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ u, 1 ≤ u → ∑ i, ∑ j, G u i j ^ 2 ≤ B) (i : Fin a) (j : Fin b) :
    IsBoundedUnder (· ≤ ·) atTop (fun u => ‖G u i j‖) := by
  refine ⟨B + 1, (eventually_ge_atTop (1 : ℝ)).mono fun u hu => ?_⟩
  simpa only [Real.norm_eq_abs] using entry_abs_le_of_frobenius_sq (G u) hB (hG u hu) i j

private theorem tendsto_matrix_mul_zero_of_entry_bounds {a b c : ℕ} {X : ℝ → Weight a b}
    {Y : ℝ → Weight b c} (hX : Tendsto X atTop (𝓝 0))
    (hY : ∀ i j, IsBoundedUnder (· ≤ ·) atTop (fun u => ‖Y u i j‖)) :
    Tendsto (fun u => X u * Y u) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  have hentry (l : Fin b) : Tendsto (fun u => X u i l) atTop (𝓝 0) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hX) i)) l
  simpa only [Finset.sum_const_zero] using (tendsto_finset_sum Finset.univ fun l _ =>
    (hentry l).zero_mul_isBoundedUnder_le (hY l j))

/-- The limiting scaled inverse annihilates the weighted filters asymptotically. -/
theorem IsSolution.limitScaledInverse_mul_weightedFilters_tendsto_zero {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) :
    Tendsto (fun u => Klimit * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let K := scaledInverse τ M
  let G := weightedFilters τ C W M
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hdiff : Tendsto (fun u => Klimit - K u) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => Klimit) atTop (𝓝 Klimit) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hK
  have hproduct : Tendsto (fun u => (Klimit - K u) * G u) atTop (𝓝 0) :=
    tendsto_matrix_mul_zero_of_entry_bounds hdiff (boundedUnder_matrix_entry hB hG)
  have hKG := h.scaledInverse_mul_weightedFilters_tendsto_zero hτ hhalf hA hC hCs
  have hsum := hKG.add hproduct
  change Tendsto (fun u => K u * G u + (Klimit - K u) * G u) atTop (𝓝 (0 + 0)) at hsum
  have heq (u : ℝ) : K u * G u + (Klimit - K u) * G u = Klimit * G u := by
    rw [← Matrix.add_mul, add_comm (K u), sub_add_cancel]
  simpa only [heq, zero_add] using hsum

private theorem projection_square_bound (U : Weight k d) {K : Weight k k} {κ : ℝ} (hκ : 0 < κ)
    (hU : (K - κ • (U * Uᵀ)).PosSemidef) (G : Weight k n) (i : Fin d) (j : Fin n) :
    κ * ((Uᵀ * G) i j) ^ 2 ≤ ∑ l, G l j * (K * G) l j := by
  let x : Fin k → ℝ := fun l => G l j
  let y := Uᵀ *ᵥ x
  have hid : dotProduct x ((U * Uᵀ) *ᵥ x) = dotProduct y y := by
    have hvec : x ᵥ* U = Uᵀ *ᵥ x := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  have hmul : κ * dotProduct y y ≤ dotProduct x (K *ᵥ x) := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hid] using hU.2 x
  have hsum : y i ^ 2 ≤ dotProduct y y := by
    simp only [dotProduct, ← pow_two]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (y a)) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hsum hκ.le).trans hmul

/-- The projection to the range frame of the limiting scaled inverse tends to zero. -/
theorem IsSolution.rangeFrame_transpose_mul_weightedFilters_tendsto_zero {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (U : Weight k d) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef) :
    Tendsto (fun u => Uᵀ * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let G := weightedFilters τ C W M
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hp := h.limitScaledInverse_mul_weightedFilters_tendsto_zero hτ hhalf hA hC hCs hK
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hpair : Tendsto (fun u => ∑ l, G u l j * (Klimit * G u) l j) atTop (𝓝 0) := by
    have hentry (l : Fin k) : Tendsto (fun u => (Klimit * G u) l j) atTop (𝓝 0) :=
      (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hp) l)) j
    simpa only [Finset.sum_const_zero] using (tendsto_finset_sum Finset.univ fun l _ =>
      isBoundedUnder_le_mul_tendsto_zero (boundedUnder_matrix_entry hB hG l j) (hentry l))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < κ * ε ^ 2 := by positivity
  have hsmall := (tendsto_order.1 hpair).2 (κ * ε ^ 2) hε'
  obtain ⟨u, hu⟩ := eventually_atTop.1 hsmall
  refine ⟨u, fun t ht => ?_⟩
  change dist ((Uᵀ * G t) i j) 0 < ε
  rw [Real.dist_eq, sub_zero]
  apply abs_lt_of_sq_lt_sq _ hε.le
  exact (mul_lt_mul_iff_of_pos_left hκ).1 ((projection_square_bound U hκ hU (G t) i j).trans_lt (hu t ht))

private theorem factor_det_isUnit {A C : Weight n n} (hA : A.PosDef) (hC : C * C = A) : IsUnit C.det := by
  refine (isUnit_iff_ne_zero).mpr fun hzero => ?_
  have he := congrArg Matrix.det hC
  rw [Matrix.det_mul, hzero, zero_mul] at he
  exact hA.det_pos.ne' he.symm

/-- For positive definite covariance, the original filters tend to zero in the range frame. -/
theorem IsSolution.rangeFrame_transpose_mul_filters_tendsto_zero {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (U : Weight k d) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef) :
    Tendsto (fun t => Uᵀ * filters (W t) (M t)) atTop (𝓝 0) := by
  have hproj := h.rangeFrame_transpose_mul_weightedFilters_tendsto_zero hτ hhalf hκ hA.posSemidef hC hCs hK U hU
  have htime : Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)
  have hmul : Continuous (fun X : Weight d n => X * C⁻¹) := continuous_id.matrix_mul continuous_const
  have heq (t : ℝ) : (Uᵀ * weightedFilters τ C W M (Real.exp (t / τ))) * C⁻¹ = Uᵀ * filters (W t) (M t) := by
    rw [weightedFilters, originalTime_exp hτ.ne', ← Matrix.mul_assoc Uᵀ (filters (W t) (M t)) C,
      Matrix.mul_nonsing_inv_cancel_right C _ (factor_det_isUnit hA hC)]
  simpa only [Function.comp_def, Matrix.zero_mul, heq] using
    (hmul.tendsto (0 : Weight d n)).comp (hproj.comp htime)

theorem matrix_entry_abs_mul_le {a b c : ℕ} {X : Weight a b} {Y : Weight b c} {p q : ℝ}
    (hX : ∀ i j, |X i j| ≤ p) (hY : ∀ i j, |Y i j| ≤ q) (i : Fin a) (j : Fin c) :
    |(X * Y) i j| ≤ (b : ℝ) * (p * q) := by
  rw [Matrix.mul_apply]
  calc
    |∑ l, X i l * Y l j| ≤ ∑ l, |X i l * Y l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin b, p * q := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hX i l) (hY l j) (abs_nonneg _) ((abs_nonneg _).trans (hX i l))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fixed_matrix_entry_abs_bound {a b : ℕ} (X : Weight a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, |X i j| ≤ B := by
  refine ⟨∑ i, ∑ j, |X i j|, by positivity, fun i j => ?_⟩
  have h : |X i j| ≤ ∑ l, |X i l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (X i l)) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => abs_nonneg (X l m))
    (Finset.mem_univ i))

/-- Positive definite covariance gives a uniform entrywise bound for the original filters. -/
theorem IsSolution.uniform_filter_entry_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ i j, |filters (W t) (M t) i j| ≤ B := by
  let C := hA.posSemidef.sqrt
  obtain ⟨hCs, hC⟩ := covariance_sqrt_factor hA.posSemidef
  obtain ⟨A₀, hA₀, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA.posSemidef hC hCs
  obtain ⟨B, hB, hBnd⟩ := fixed_matrix_entry_abs_bound C⁻¹
  refine ⟨(n : ℝ) * ((A₀ + 1) * B), by positivity, fun t ht i j => ?_⟩
  let u := Real.exp (t / τ)
  have hu : 1 ≤ u := by
    dsimp only [u]
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have heq : weightedFilters τ C W M u * C⁻¹ = filters (W t) (M t) := by
    dsimp only [weightedFilters, u]
    rw [originalTime_exp hτ.ne', Matrix.mul_nonsing_inv_cancel_right C _ (factor_det_isUnit hA hC)]
  rw [← heq]
  exact matrix_entry_abs_mul_le
    (entry_abs_le_of_frobenius_sq (weightedFilters τ C W M u) hA₀ (hG u hu)) hBnd i j

private theorem identity_scale_psd {a : ℕ} {c : ℝ} (hc : 0 ≤ c) : (c • (1 : Weight a a)).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · change _ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc ((Matrix.PosSemidef.one : (1 : Weight a a).PosSemidef).2 v)

theorem lateral_cap_of_frobenius_bound {M : Weight k k} (hM : M.PosDef) {B : ℝ}
    (hB : ∑ i, ∑ j, M i j ^ 2 ≤ B) : (((B + 1) : ℝ) • (1 : Weight k k) - M).PosSemidef := by
  let a := ∑ i, ∑ j, M i j ^ 2
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hGram : (a • (1 : Weight k k) - M * M).PosSemidef := by
    simpa only [hMs, a] using gram_le_frobenius_sq M
  have hs := Matrix.posSemidef_self_mul_conjTranspose (M - 1)
  rw [Matrix.conjTranspose_sub, hM.isHermitian.eq, Matrix.conjTranspose_one] at hs
  have hsum := ((hGram.add (identity_scale_psd (sub_nonneg.mpr hB))).add hs).add hM.posSemidef
  change ((a • (1 : Weight k k) - M * M) + (B - a) • 1 + (M - 1) * (M - 1) + M).PosSemidef at hsum
  have he : (a • (1 : Weight k k) - M * M) + (B - a) • 1 + (M - 1) * (M - 1) + M =
      (B + 1) • 1 - M := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    module
  simpa only [he] using hsum

private theorem compressed_filter_residual (U : Weight k d) (V : Weight k r)
    (hproj : U * Uᵀ + V * Vᵀ = 1) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    compress V M * (Vᵀ * filters W M) - Vᵀ * W = -(Vᵀ * M * U * (Uᵀ * filters W M)) := by
  let F := filters W M
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hM.det_pos.ne'.isUnit
  have hsplit : Vᵀ * W = (Vᵀ * M * U) * (Uᵀ * F) + compress V M * (Vᵀ * F) := by
    calc
      _ = Vᵀ * (M * ((U * Uᵀ + V * Vᵀ) * F)) := by rw [hproj, Matrix.one_mul, hMF]
      _ = _ := by simp only [compress, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [hsplit]
  abel

/-- The error in the kernel-frame feedforward equation, before multiplying by the inverse of the
compressed lateral matrix, decays entrywise at least as `exp (−t/(2τ))`. -/
theorem IsSolution.compressed_filter_residual_entry_bound {τ κ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hκ : 0 < κ) {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ i j,
      |((compress V (M t)) * (Vᵀ * filters (W t) (M t)) - Vᵀ * W t) i j| ≤
        B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ hhalf hA
  obtain ⟨B₂, hB₂, hUt⟩ := fixed_matrix_entry_abs_bound Uᵀ
  let b := B₀ + 1
  let L := (k : ℝ) * (B₂ * B₁)
  let R := Real.sqrt (b / κ)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨(d : ℝ) * (R * L), by positivity, fun t ht i j => ?_⟩
  have hM : (M t).PosDef := (h t ht).1
  have hB : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B₀ := by
    exact (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hM₀ t ht)
  have hcap : (b • (1 : Weight r r) - compress V (M t)).PosSemidef := by
    simpa only [b, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hB) V
  let e := Real.exp (-(t / (2 * τ)))
  have he : e ^ 2 = Real.exp (-(t / τ)) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp [hτ.ne']
    ring
  have hcross (i : Fin r) (j : Fin d) : |(Vᵀ * M t * U) i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR (Real.exp_pos _).le)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), he]
    have hsq := h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j
    exact hsq.trans_eq (by ring)
  have hUF (i : Fin d) (j : Fin n) : |(Uᵀ * filters (W t) (M t)) i j| ≤ L :=
    matrix_entry_abs_mul_le hUt (hF t ht) i j
  rw [compressed_filter_residual U V hproj (W t) hM, Matrix.neg_apply, abs_neg]
  exact (matrix_entry_abs_mul_le hcross hUF i j).trans_eq (by change _ = (d : ℝ) * (R * L) * e; ring)

end HebbianPCA
