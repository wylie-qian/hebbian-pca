import HebbianPCA.SlowConvergence

/-! Compact tail domains for the actual slow trajectories. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

/-- Positive semidefiniteness is a closed condition in the entrywise matrix topology. -/
theorem isClosed_posSemidef_matrices (a : ℕ) : IsClosed {X : Weight a a | X.PosSemidef} := by
  have hs : IsClosed {X : Weight a a | Xᴴ = X} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hq (v : Fin a → ℝ) : IsClosed {X : Weight a a | 0 ≤ dotProduct (star v) (X *ᵥ v)} :=
    isClosed_le continuous_const (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const))
  have heq : {X : Weight a a | X.PosSemidef} = {X : Weight a a | Xᴴ = X} ∩
      ⋂ v : Fin a → ℝ, {X : Weight a a | 0 ≤ dotProduct (star v) (X *ᵥ v)} := by
    ext X
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Matrix.PosSemidef, Matrix.IsHermitian]
  rw [heq]
  exact hs.inter (isClosed_iInter hq)

/-- A positive scalar floor is sufficient for positive definiteness. -/
theorem posDef_of_positive_matrix_floor {a : ℕ} {X : Weight a a} {c : ℝ} (hc : 0 < c)
    (hX : (X - c • (1 : Weight a a)).PosSemidef) : X.PosDef := by
  have hP := hX.add (psd_scale (Matrix.PosSemidef.one : (1 : Weight a a).PosSemidef) hc.le)
  rw [sub_add_cancel] at hP
  refine ⟨hP.1, fun v hv => ?_⟩
  have hvpos : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight a a).PosDef).2 v hv
  have hcomp := hX.2 v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hcomp
  exact (mul_pos hc hvpos).trans_le hcomp

private def entryBox (a b : ℕ) (R : ℝ) : Set (Weight a b) :=
  (univ : Set (Fin a)).pi fun _ => (univ : Set (Fin b)).pi fun _ => Icc (-R) R

private theorem isCompact_entryBox (a b : ℕ) (R : ℝ) : IsCompact (entryBox a b R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private theorem mem_entryBox_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∑ i, ∑ j, X i j ^ 2 ≤ B) : X ∈ entryBox a b (B + 1) := by
  change ∀ i ∈ (univ : Set (Fin a)), ∀ j ∈ (univ : Set (Fin b)), X i j ∈ Icc (-(B + 1)) (B + 1)
  intro i _ j _
  have hx := (entry_sq_le_frobenius_sq X i j).trans hX
  apply abs_le.mp
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hx, hB, sq_nonneg B]

/-- A single compact set contains both original weights at every nonnegative time. -/
theorem IsSolution.exists_original_weight_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ K : Set (State k n), IsCompact K ∧ ∀ t ≥ 0, (W t, M t) ∈ K := by
  obtain ⟨B, hB, hWM⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  refine ⟨entryBox k n (B + 1) ×ˢ entryBox k k (B + 1),
    (isCompact_entryBox _ _ _).prod (isCompact_entryBox _ _ _), fun t ht => ?_⟩
  constructor
  · apply mem_entryBox_of_frobenius_sq _ hB
    exact (le_add_of_nonneg_right (show 0 ≤ ∑ i, ∑ j, M t i j ^ 2 by positivity)).trans (hWM t ht)
  · apply mem_entryBox_of_frobenius_sq _ hB
    exact (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hWM t ht)

theorem continuousOn_psdSquareRoot_posDef (a : ℕ) :
    ContinuousOn (fun X : Weight a a => psdSquareRoot X) {X | X.PosDef} := by
  intro X hX
  have hEventually : ∀ᶠ B in 𝓝[{Y : Weight a a | Y.PosDef}] X, B.PosDef := self_mem_nhdsWithin
  exact tendsto_psdSquareRoot_of_posDef hX continuousWithinAt_id
    (hEventually.mono fun _ h => h.posSemidef)

theorem continuousAt_matrix_inverse_posDef {a : ℕ} {X : Weight a a} (hX : X.PosDef) :
    ContinuousAt (fun B : Weight a a => B⁻¹) X := by
  have hi : ContinuousAt Ring.inverse X.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hX.det_pos.ne'
  exact continuousAt_matrix_inv X hi

theorem continuousOn_matrix_inverse_posDef (a : ℕ) :
    ContinuousOn (fun B : Weight a a => B⁻¹) {X | X.PosDef} :=
  fun _ h => (continuousAt_matrix_inverse_posDef h).continuousWithinAt

theorem continuousAt_psdSquareRoot_gram {Y : Weight r n} (hY : (Y * Yᵀ).PosDef) :
    ContinuousAt (fun X : Weight r n => psdSquareRoot (X * Xᵀ)) Y := by
  have hg : Continuous (fun X : Weight r n => X * Xᵀ) := continuous_id.matrix_mul continuous_id.matrix_transpose
  apply tendsto_psdSquareRoot_of_posDef hY (hg.tendsto Y)
  exact Eventually.of_forall fun X => by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X

private theorem endpoint_gram_floor_of_compressed_square_floor {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    (V : Weight k r) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ᶠ t in atTop, (compress V (M t * M t) - a ^ 2 • (1 : Weight r r)).PosSemidef) :
    ∀ᶠ t in atTop, ((Vᵀ * W t) * (Vᵀ * W t)ᵀ - (a / 2) ^ 2 • (1 : Weight r r)).PosSemidef := by
  let D₀ := compress V (defect (1 / 2) (W 0) (M 0))
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDsymm : D₀.IsSymm := by
    simp only [D₀, Matrix.IsSymm, compress, defect, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_transpose, hMs, Matrix.mul_assoc]
  obtain ⟨b, hb, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDsymm
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (-4 : ℝ) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp hbase
  have hsmall : ∀ᶠ t in atTop, b * Real.exp (-(4 * t)) < a ^ 2 - (a / 2) ^ 2 := by
    have hlim : Tendsto (fun t : ℝ => b * Real.exp (-(4 * t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hExp.const_mul b
    exact (tendsto_order.1 hlim).2 _ (by nlinarith only [sq_pos_of_pos ha])
  filter_upwards [hfloor, hsmall, eventually_ge_atTop (0 : ℝ)] with t hfloor hsmall ht
  let e := Real.exp (-(4 * t))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hg : (Vᵀ * W t) * (Vᵀ * W t)ᵀ = compress V (M t * M t) +
      compress V (defect (1 / 2) (W t) (M t)) := by
    simp only [compress, defect, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hd : compress V (defect (1 / 2) (W t) (M t)) = e • D₀ := by
    simp only [h.endpoint_defect_eq hA ht, e, D₀, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hrest : 0 ≤ a ^ 2 - (a / 2) ^ 2 - e * b := by
    change b * e < a ^ 2 - (a / 2) ^ 2 at hsmall
    nlinarith only [hsmall]
  have hs := (hfloor.add (psd_scale hD he)).add
    (psd_scale (Matrix.PosSemidef.one : (1 : Weight r r).PosSemidef) hrest)
  have hEq : compress V (M t * M t) - a ^ 2 • (1 : Weight r r) + e • (D₀ + b • 1) +
        (a ^ 2 - (a / 2) ^ 2 - e * b) • 1 = (Vᵀ * W t) * (Vᵀ * W t)ᵀ - (a / 2) ^ 2 • 1 := by
    rw [hg, hd, smul_add, smul_smul]
    module
  exact hEq ▸ hs

/-- The endpoint slow trajectory has a compact tail whose entire Gram matrices have a
strict positive floor. -/
theorem IsSolution.exists_endpoint_slow_compact {A : Weight n n} (hA : A.PosDef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    {Klimit : Weight k k} (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (U : Weight k d) (V : Weight k r) (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0)
    (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : Set (Weight r n), IsCompact K ∧
      (∀ Y ∈ K, (Y * Yᵀ - c ^ 2 • (1 : Weight r r)).PosSemidef) ∧
      ∀ᶠ t in atTop, Vᵀ * W t ∈ K := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨a, ha, hsq⟩ := h.eventually_compressed_square_floor hτ le_rfl hA hK U V hV hKV hproj
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hGram := endpoint_gram_floor_of_compressed_square_floor hAs h V ha hsq
  obtain ⟨K₀, hK₀, hIn⟩ := h.exists_original_weight_compact hτ le_rfl hA.posSemidef
  let Y := fun p : State k n => Vᵀ * p.1
  let D := {X : Weight r n | (X * Xᵀ - (a / 2) ^ 2 • (1 : Weight r r)).PosSemidef}
  have hY : Continuous Y := continuous_const.matrix_mul continuous_fst
  have hClosed : IsClosed D := by
    apply (isClosed_posSemidef_matrices r).preimage
    exact (continuous_id.matrix_mul continuous_id.matrix_transpose).sub continuous_const
  refine ⟨a / 2, half_pos ha, (Y '' K₀) ∩ D, (hK₀.image hY).inter_right hClosed, fun X hx => hx.2, ?_⟩
  filter_upwards [hGram, eventually_ge_atTop (0 : ℝ)] with t hGram ht
  exact ⟨⟨(W t, M t), hIn t ht, rfl⟩, hGram⟩

/-- Square of the ideal lateral matrix, written directly in the strict slow coordinates. -/
noncomputable def slowLateralSquare (τ : ℝ) (p : State r n) : Weight r r :=
  (2 * τ)⁻¹ • (p.1 * p.1ᵀ - (1 - 2 * τ) • p.2)

noncomputable def slowDefectRoot (p : State r n) : Weight r r := psdSquareRoot p.2

noncomputable def slowPolarRoot (p : State r n) : Weight r r := psdSquareRoot (p.1 * p.1ᵀ)

noncomputable def slowPolarFrame (p : State r n) : Weight r n := (slowPolarRoot p)⁻¹ * p.1

/-- The strict slow state domain with a common spectral floor on the three squared roots. -/
def strictSlowDomain (τ c : ℝ) : Set (State r n) :=
  {p | (p.2 - c • (1 : Weight r r)).PosSemidef ∧
    (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef ∧
    (p.1 * p.1ᵀ - c • (1 : Weight r r)).PosSemidef}

theorem idealSlowLateral_eq_psdSquareRoot (τ : ℝ) (p : State r n) :
    idealSlowLateral τ p.1 p.2 = psdSquareRoot (slowLateralSquare τ p) := rfl

theorem continuous_slowLateralSquare (τ : ℝ) : Continuous (slowLateralSquare (r := r) (n := n) τ) := by
  unfold slowLateralSquare
  fun_prop

theorem isClosed_strictSlowDomain (τ c : ℝ) : IsClosed (strictSlowDomain (r := r) (n := n) τ c) := by
  have hT : IsClosed {p : State r n | (p.2 - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage (continuous_snd.sub continuous_const)
  have hN : IsClosed {p : State r n | (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage ((continuous_slowLateralSquare τ).sub continuous_const)
  have hR : IsClosed {p : State r n | (p.1 * p.1ᵀ - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage
      ((continuous_fst.matrix_mul continuous_fst.matrix_transpose).sub continuous_const)
  exact hT.inter (hN.inter hR)

theorem slowLateralSquare_combination {τ : ℝ} (hτ : 0 < τ) (p : State r n) :
    (2 * τ) • slowLateralSquare τ p + (1 - 2 * τ) • p.2 = p.1 * p.1ᵀ := by
  rw [slowLateralSquare, smul_smul, mul_inv_cancel₀ (by positivity : 2 * τ ≠ 0), one_smul, sub_add_cancel]

theorem slowLateralSquare_eq_compressed_square {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    slowLateralSquare τ (Vᵀ * W, compress V (normalizedDefect τ W M)) = compress V (M * M) := by
  have he := compressedGramRoot_sq_in_coordinates (show 1 - 2 * τ ≠ 0 by linarith) V W hM
  dsimp only at he
  unfold slowLateralSquare
  dsimp only
  rw [← he, smul_smul, inv_mul_cancel₀ (by positivity : 2 * τ ≠ 0), one_smul,
    (compressedGramRoot_spec V hM).2]

private theorem continuous_project_slow (τ : ℝ) (V : Weight k r) :
    Continuous (fun p : State k n => (Vᵀ * p.1, compress V (normalizedDefect τ p.1 p.2))) := by
  unfold compress normalizedDefect defect
  fun_prop

theorem IsSolution.original_weights_continuousOn {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) :
    ContinuousOn (fun t => (W t, M t)) (Ici (0 : ℝ)) := by
  intro t ht
  obtain ⟨_, hW, hM⟩ := h t ht
  exact (continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j =>
    (hW i j).continuousWithinAt).prodMk (continuousWithinAt_pi.2 fun i =>
      continuousWithinAt_pi.2 fun j => (hM i j).continuousWithinAt)

/-- The projected slow coordinates are continuous through the original initial time. -/
theorem IsSolution.projected_slowCoordinates_continuousOn {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) (V : Weight k r) :
    ContinuousOn (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))) (Ici (0 : ℝ)) :=
  (continuous_project_slow τ V).comp_continuousOn' h.original_weights_continuousOn

theorem IsSolution.projected_feedforward_continuousOn {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) (V : Weight k r) :
    ContinuousOn (fun t => Vᵀ * W t) (Ici (0 : ℝ)) :=
  (h.projected_slowCoordinates_continuousOn V).fst

private theorem IsSolution.exists_strict_slow_domain_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : Set (State r n), IsCompact K ∧ K ⊆ strictSlowDomain τ c ∧
      ∀ᶠ t in atTop, (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))) ∈ K := by
  obtain ⟨c, hc, hFloor⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨K₀, hCompact, hIn⟩ := h.exists_original_weight_compact hτ hhalf.le hA.posSemidef
  let proj := fun p : State k n => (Vᵀ * p.1, compress V (normalizedDefect τ p.1 p.2))
  let K := (proj '' K₀) ∩ strictSlowDomain τ c
  refine ⟨c, hc, K, (hCompact.image (continuous_project_slow τ V)).inter_right (isClosed_strictSlowDomain τ c),
    fun _ hp => hp.2, ?_⟩
  filter_upwards [hFloor, eventually_ge_atTop (0 : ℝ)] with t htFloor ht
  refine ⟨⟨(W t, M t), hIn t ht, rfl⟩, ?_⟩
  let p := proj (W t, M t)
  have hN : (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef := by
    simpa only [p, proj, slowLateralSquare_eq_compressed_square hτ hhalf V (W t) (h t ht).1] using htFloor.2
  have hT : (p.2 - c • (1 : Weight r r)).PosSemidef := htFloor.1
  refine ⟨hT, hN, ?_⟩
  have hq : 0 ≤ 2 * τ := by positivity
  have hε : 0 ≤ 1 - 2 * τ := by linarith
  have hh := (psd_scale hN hq).add (psd_scale hT hε)
  have he : (2 * τ) • (slowLateralSquare τ p - c • (1 : Weight r r)) +
      (1 - 2 * τ) • (p.2 - c • (1 : Weight r r)) = p.1 * p.1ᵀ - c • 1 := by
    rw [← slowLateralSquare_combination hτ p]
    module
  exact he ▸ hh

private theorem psdSquareRoot_data_of_floor {a : ℕ} {P : Weight a a} {c : ℝ}
    (hc : 0 < c) (hP : (P - c • (1 : Weight a a)).PosSemidef) :
    (psdSquareRoot P).PosDef ∧ psdSquareRoot P * psdSquareRoot P = P ∧
      (psdSquareRoot P - Real.sqrt c • (1 : Weight a a)).PosSemidef := by
  have h := posDef_of_positive_matrix_floor hc hP
  have he := psdSquareRoot_sq h.posSemidef
  refine ⟨psdSquareRoot_posDef h, he, root_floor_of_square_floor (psdSquareRoot_posSemidef P) (Real.sqrt_nonneg c) ?_⟩
  rwa [he, Real.sq_sqrt hc.le]

/-- Root and polar identities valid everywhere on the strict slow state domain. -/
theorem strictSlowDomain_root_data {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) {p : State r n}
    (hp : p ∈ strictSlowDomain τ c) :
    let N := idealSlowLateral τ p.1 p.2
    let S := slowDefectRoot p
    let R := slowPolarRoot p
    let Q := slowPolarFrame p
    N.PosDef ∧ S.PosDef ∧ R.PosDef ∧
      (N - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      (S - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      (R - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      N * N = slowLateralSquare τ p ∧ S * S = p.2 ∧ R * R = p.1 * p.1ᵀ ∧
      R * R = (2 * τ) • (N * N) + (1 - 2 * τ) • (S * S) ∧ Q * Qᵀ = 1 ∧ p.1 * Qᵀ = R := by
  dsimp only
  rw [idealSlowLateral_eq_psdSquareRoot]
  obtain ⟨hTp, hNp, hRp⟩ := hp
  obtain ⟨hN, hNs, hNc⟩ := psdSquareRoot_data_of_floor hc hNp
  obtain ⟨hS, hSs, hSc⟩ := psdSquareRoot_data_of_floor hc hTp
  obtain ⟨hR, hRs, hRc⟩ := psdSquareRoot_data_of_floor hc hRp
  have hR' : (slowPolarRoot p).PosDef := hR
  have hRs' : slowPolarRoot p * slowPolarRoot p = p.1 * p.1ᵀ := hRs
  obtain ⟨hQQ, hYQ⟩ := polar_rectangular_gram hR' p.1 hRs'.symm
  have he : slowPolarRoot p * slowPolarRoot p =
      (2 * τ) • (psdSquareRoot (slowLateralSquare τ p) * psdSquareRoot (slowLateralSquare τ p)) +
        (1 - 2 * τ) • (slowDefectRoot p * slowDefectRoot p) := by
    rw [hRs', hNs, show slowDefectRoot p * slowDefectRoot p = p.2 from hSs]
    exact (slowLateralSquare_combination hτ p).symm
  exact ⟨hN, hS, hR, hNc, hSc, hRc, hNs, hSs, hRs, he, hQQ, hYQ⟩

/-- The roots, inverse roots and polar frame are continuous on any subset with the stated floors. -/
theorem continuousOn_strictSlow_root_functions {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {K : Set (State r n)} (hK : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (fun p => idealSlowLateral τ p.1 p.2) K ∧
      ContinuousOn slowDefectRoot K ∧ ContinuousOn slowPolarRoot K ∧
      ContinuousOn (fun p => (idealSlowLateral τ p.1 p.2)⁻¹) K ∧
      ContinuousOn (fun p => (slowDefectRoot p)⁻¹) K ∧ ContinuousOn (fun p => (slowPolarRoot p)⁻¹) K ∧
      ContinuousOn slowPolarFrame K := by
  have hN : ContinuousOn (fun p => idealSlowLateral τ p.1 p.2) K := by
    simp only [idealSlowLateral_eq_psdSquareRoot]
    exact (continuousOn_psdSquareRoot_posDef r).comp' (continuous_slowLateralSquare τ).continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).2.1)
  have hS : ContinuousOn slowDefectRoot K :=
    (continuousOn_psdSquareRoot_posDef r).comp' continuous_snd.continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).1)
  have hR : ContinuousOn slowPolarRoot K :=
    (continuousOn_psdSquareRoot_posDef r).comp' (continuous_fst.matrix_mul continuous_fst.matrix_transpose).continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).2.2)
  have hNi : ContinuousOn (fun p => (idealSlowLateral τ p.1 p.2)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hN fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).1
  have hSi : ContinuousOn (fun p => (slowDefectRoot p)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hS fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).2.1
  have hRi : ContinuousOn (fun p => (slowPolarRoot p)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hR fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).2.2.1
  have hmul : Continuous (fun p : Weight r r × Weight r n => p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  have hQ : ContinuousOn slowPolarFrame K := hmul.comp_continuousOn' (hRi.prodMk continuous_fst.continuousOn)
  exact ⟨hN, hS, hR, hNi, hSi, hRi, hQ⟩

theorem continuous_frobenius_sq (a b : ℕ) : Continuous (fun X : Weight a b => ∑ i, ∑ j, X i j ^ 2) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (continuous_apply_apply i j).pow 2

/-- A continuous matrix-valued function has a uniform Frobenius cap on a compact level set. -/
theorem compact_frobenius_sq_bound {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {a b : ℕ} {F : α → Weight a b} (hF : ContinuousOn F K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, (∑ i, ∑ j, F x i j ^ 2) ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image ((continuous_frobenius_sq a b).comp_continuousOn' hF)
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-- A common Frobenius bound for the coordinate matrices and the matrix functions used in the
slow energy and residual. -/
structure SlowFrobeniusBounds (τ b : ℝ) (p : State r n) : Prop where
  feedforward : (∑ i, ∑ j, p.1 i j ^ 2) ≤ b
  defect : (∑ i, ∑ j, p.2 i j ^ 2) ≤ b
  lateralSquare : (∑ i, ∑ j, slowLateralSquare τ p i j ^ 2) ≤ b
  lateral : (∑ i, ∑ j, idealSlowLateral τ p.1 p.2 i j ^ 2) ≤ b
  defectRoot : (∑ i, ∑ j, slowDefectRoot p i j ^ 2) ≤ b
  polarRoot : (∑ i, ∑ j, slowPolarRoot p i j ^ 2) ≤ b
  lateralInverse : (∑ i, ∑ j, (idealSlowLateral τ p.1 p.2)⁻¹ i j ^ 2) ≤ b
  defectInverse : (∑ i, ∑ j, (slowDefectRoot p)⁻¹ i j ^ 2) ≤ b
  polarInverse : (∑ i, ∑ j, (slowPolarRoot p)⁻¹ i j ^ 2) ≤ b
  polarFrame : (∑ i, ∑ j, slowPolarFrame p i j ^ 2) ≤ b

theorem strictSlow_frobenius_bounds_on_compact {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {K : Set (State r n)} (hK : IsCompact K) (hD : K ⊆ strictSlowDomain τ c) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K, SlowFrobeniusBounds τ b p := by
  obtain ⟨hN, hS, hR, hNi, hSi, hRi, hQ⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  obtain ⟨bY, hbY, cbY⟩ := compact_frobenius_sq_bound hK continuous_fst.continuousOn
  obtain ⟨bT, hbT, cbT⟩ := compact_frobenius_sq_bound hK continuous_snd.continuousOn
  obtain ⟨bP, hbP, cbP⟩ := compact_frobenius_sq_bound hK (continuous_slowLateralSquare τ).continuousOn
  obtain ⟨bN, hbN, cbN⟩ := compact_frobenius_sq_bound hK hN
  obtain ⟨bS, hbS, cbS⟩ := compact_frobenius_sq_bound hK hS
  obtain ⟨bR, hbR, cbR⟩ := compact_frobenius_sq_bound hK hR
  obtain ⟨bNi, hbNi, cbNi⟩ := compact_frobenius_sq_bound hK hNi
  obtain ⟨bSi, hbSi, cbSi⟩ := compact_frobenius_sq_bound hK hSi
  obtain ⟨bRi, hbRi, cbRi⟩ := compact_frobenius_sq_bound hK hRi
  obtain ⟨bQ, hbQ, cbQ⟩ := compact_frobenius_sq_bound hK hQ
  refine ⟨bY + bT + bP + bN + bS + bR + bNi + bSi + bRi + bQ, by positivity, fun p hp => ?_⟩
  refine ⟨(cbY p hp).trans ?_, (cbT p hp).trans ?_, (cbP p hp).trans ?_, (cbN p hp).trans ?_,
    (cbS p hp).trans ?_, (cbR p hp).trans ?_, (cbNi p hp).trans ?_, (cbSi p hp).trans ?_,
    (cbRi p hp).trans ?_, (cbQ p hp).trans ?_⟩
  all_goals linarith only [hbY, hbT, hbP, hbN, hbS, hbR, hbNi, hbSi, hbRi, hbQ]

/-- A compact tail domain for the true strict slow trajectory with uniform root and inverse
bounds, including all quantities in the polar-gradient comparison. -/
theorem IsSolution.exists_strict_slow_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ (c b : ℝ) (K : Set (State r n)), 0 < c ∧ 0 ≤ b ∧ IsCompact K ∧ K ⊆ strictSlowDomain τ c ∧
      (∀ p ∈ K, SlowFrobeniusBounds τ b p) ∧
      ∀ᶠ t in atTop, (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))) ∈ K := by
  obtain ⟨c, hc, K, hKc, hDomain, hTail⟩ := h.exists_strict_slow_domain_compact hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨b, hb, hBounds⟩ := strictSlow_frobenius_bounds_on_compact hτ hc hKc hDomain
  exact ⟨c, b, K, hc, hb, hKc, hDomain, hBounds, hTail⟩

end HebbianPCA
