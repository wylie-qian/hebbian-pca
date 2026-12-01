import HebbianPCA.CompressedError

/-! The projected solution follows the ideal slow equations up to an exponential error. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

private noncomputable def psdRootOrZero (B : Weight r r) : Weight r r := by
  classical
  exact if h : B.PosSemidef then h.sqrt else 0

/-- Lateral matrix determined by the slow coordinates in the strict timescale range. -/
noncomputable def idealSlowLateral (τ : ℝ) (X : Weight r n) (T : Weight r r) : Weight r r :=
  psdRootOrZero ((2 * τ)⁻¹ • (X * Xᵀ - (1 - 2 * τ) • T))

/-- Feedforward rate of the ideal system. -/
noncomputable def idealSlowFeedforward (A : Weight n n) (X : Weight r n) (N : Weight r r) : Weight r n :=
  (2 : ℝ) • (N⁻¹ * X * A - X)

/-- Difference between the actual and ideal projected feedforward rates. -/
noncomputable def slowFeedforwardError (A : Weight n n) (X F : Weight r n) (N : Weight r r) : Weight r n :=
  (2 : ℝ) • ((F - N⁻¹ * X) * A)

theorem idealSlowLateral_eq_compressedGramRoot {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    idealSlowLateral τ (Vᵀ * W) (compress V (normalizedDefect τ W M)) = compressedGramRoot V M := by
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  have hq : 2 * τ ≠ 0 := by positivity
  have hsquare := compressedGramRoot_sq_in_coordinates hε V W hM
  dsimp only at hsquare
  unfold idealSlowLateral
  rw [← hsquare, smul_smul, inv_mul_cancel₀ hq, one_smul, (compressedGramRoot_spec V hM).2]
  rfl

private theorem hasDerivWithinAt_const_left_matrix_mul {a b c : ℕ}
    (L : Weight a b) {X : ℝ → Weight b c} {X' : Weight b c} {s : Set ℝ} {t : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (L * X u) i j) ((L * X') i j) s t := by
  simpa only [Matrix.zero_mul, zero_add] using
    hasDerivWithinAt_matrix_mul_apply (X' := (0 : Weight a b))
      (fun a b => hasDerivWithinAt_const t s (L a b)) hd i j

private theorem hasDerivWithinAt_const_right_matrix_mul {a b c : ℕ}
    {X : ℝ → Weight a b} {X' : Weight a b} (R : Weight b c) {s : Set ℝ} {t : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * R) i j) ((X' * R) i j) s t := by
  simpa only [Matrix.mul_zero, add_zero] using
    hasDerivWithinAt_matrix_mul_apply (Y' := (0 : Weight b c)) hd
      (fun a b => hasDerivWithinAt_const t s (R a b)) i j

/-- Projecting the original feedforward equation gives the ideal rate plus the filter error. -/
theorem IsSolution.hasDerivWithinAt_projected_feedforward {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (V : Weight k r) (N : Weight r r) {t : ℝ} (ht : 0 ≤ t) (i : Fin r) (j : Fin n) :
    let X := Vᵀ * W t
    let F := Vᵀ * filters (W t) (M t)
    HasDerivWithinAt (fun u => (Vᵀ * W u) i j)
      ((idealSlowFeedforward A X N + slowFeedforwardError A X F N) i j) (Ici 0) t := by
  dsimp only
  have he : Vᵀ * rhsW A (W t) (M t) =
      idealSlowFeedforward A (Vᵀ * W t) N + slowFeedforwardError A (Vᵀ * W t)
        (Vᵀ * filters (W t) (M t)) N := by
    simp only [rhsW, idealSlowFeedforward, slowFeedforwardError, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    module
  rw [← he]
  exact hasDerivWithinAt_const_left_matrix_mul Vᵀ (h t ht).2.1 i j

/-- The compressed normalized defect obeys its ideal equation exactly. -/
theorem IsSolution.hasDerivWithinAt_projected_normalizedDefect {τ : ℝ} (hτ : τ ≠ 0)
    (hε : 1 - 2 * τ ≠ 0) {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (V : Weight k r) {t : ℝ} (ht : 0 ≤ t) (i j : Fin r) :
    let T := compress V (normalizedDefect τ (W t) (M t))
    let N := compressedGramRoot V (M t)
    HasDerivWithinAt (fun u => compress V (normalizedDefect τ (W u) (M u)) i j)
      (((4 : ℝ) • (N * N - T)) i j) (Ici 0) t := by
  dsimp only
  rw [(compressedGramRoot_spec V (h t ht).1).2]
  have hd := hasDerivWithinAt_const_right_matrix_mul V
    (hasDerivWithinAt_const_left_matrix_mul Vᵀ (h.hasDerivWithinAt_normalizedDefect hτ hε hA ht)) i j
  simpa only [compress, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul] using hd

private theorem feedforwardError_entry_bound {A : Weight n n} {X F : Weight r n} {N : Weight r r}
    {B R e : ℝ} (hA : ∀ i j, |A i j| ≤ R)
    (hF : ∀ i j, |(F - N⁻¹ * X) i j| ≤ B * e) (i : Fin r) (j : Fin n) :
    |slowFeedforwardError A X F N i j| ≤ 2 * (n : ℝ) * (B * R) * e := by
  simp only [slowFeedforwardError, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  exact (mul_le_mul_of_nonneg_left (matrix_entry_abs_mul_le hF hA i j) (by norm_num)).trans_eq (by ring)

/-- On the tail of a trajectory, the original projected weights solve the strict slow equations
with an exponentially decaying feedforward perturbation and exact normalized-defect derivative. -/
theorem IsSolution.eventually_slowDynamics {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let X := fun s => Vᵀ * W s
      let T := fun s => compress V (normalizedDefect τ (W s) (M s))
      let N := idealSlowLateral τ (X t) (T t)
      let E := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) N
      N.PosDef ∧
        (∀ i j, HasDerivWithinAt (fun s => X s i j) ((idealSlowFeedforward A (X t) N + E) i j) (Ici 0) t) ∧
        (∀ i j, HasDerivWithinAt (fun s => T s i j) (((4 : ℝ) • (N * N - T t)) i j) (Ici 0) t) ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) := by
  obtain ⟨B, hB, hErr⟩ := h.eventually_compressedGramRoot_filter_error hτ hhalf.le hκ hA hK hdom U V hU hV hKV hproj
  obtain ⟨R, hR, hAbound⟩ := fixed_matrix_entry_abs_bound A
  refine ⟨2 * (n : ℝ) * (B * R), by positivity, ?_⟩
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  filter_upwards [hErr, eventually_ge_atTop (0 : ℝ)] with t ht₀ ht
  dsimp only at ht₀ ⊢
  rw [idealSlowLateral_eq_compressedGramRoot hτ hhalf V (W t) (h t ht).1]
  exact ⟨ht₀.1, h.hasDerivWithinAt_projected_feedforward V _ ht,
    h.hasDerivWithinAt_projected_normalizedDefect hτ.ne' hε hAs V ht,
    feedforwardError_entry_bound hAbound ht₀.2⟩

/-- At the endpoint the unnormalized defect simply decays at rate four. -/
theorem IsSolution.endpoint_defect_eq {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    defect (1 / 2) (W t) (M t) = Real.exp (-(4 * t)) • defect (1 / 2) (W 0) (M 0) := by
  ext i j
  let D := fun u => defect (1 / 2) (W u) (M u) i j
  let f := fun u => Real.exp (4 * u) * D u
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt D ((-4) * D u) (Ici 0) u := by
    have hx := h.hasDerivWithinAt_defect (by norm_num : (1 / 2 : ℝ) ≠ 0) hA hu i j
    simpa only [show 4 * (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_smul, add_zero,
      Matrix.smul_apply, smul_eq_mul, D] using hx
  have hf (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f 0 (Ici 0) u := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (Real.exp (4 * u) * 4) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul 4).exp
    convert he.hasDerivWithinAt.mul (hd u hu) using 1
    ring
  have hcont : ContinuousOn f (Ici 0) := fun u hu => (hf u hu).continuousWithinAt
  have hdi (u : ℝ) (hu : u ∈ interior (Ici (0 : ℝ))) :
      HasDerivWithinAt f 0 (interior (Ici (0 : ℝ))) u :=
    (hf u (interior_subset hu)).mono interior_subset
  have ha : AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    hcont hdi fun _ _ => le_rfl
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    hcont hdi fun _ _ => le_rfl
  have hf_eq : f t = f 0 := le_antisymm (ha left_mem_Ici ht ht) (hm left_mem_Ici ht ht)
  change Real.exp (4 * t) * D t = Real.exp (4 * 0) * D 0 at hf_eq
  rw [mul_zero, Real.exp_zero, one_mul] at hf_eq
  have hh := congrArg (fun x : ℝ => Real.exp (-(4 * t)) * x) hf_eq
  change Real.exp (-(4 * t)) * (Real.exp (4 * t) * D t) = Real.exp (-(4 * t)) * D 0 at hh
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
  exact hh

/-- Lateral matrix of the endpoint system, determined by the projected feedforward weights alone. -/
noncomputable def idealEndpointLateral (X : Weight r n) : Weight r r := psdRootOrZero (X * Xᵀ)

private theorem idealEndpointLateral_spec (X : Weight r n) :
    (idealEndpointLateral X).PosSemidef ∧
      idealEndpointLateral X * idealEndpointLateral X = X * Xᵀ := by
  have hp : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X
  rw [idealEndpointLateral, psdRootOrZero, dif_pos hp]
  exact ⟨hp.posSemidef_sqrt, by simpa only [pow_two] using hp.sq_sqrt⟩

private theorem endpoint_compressed_gram (V : Weight k r) (W : Weight k n) (M : Weight k k) :
    (Vᵀ * W) * (Vᵀ * W)ᵀ = compress V (M * M) + compress V (defect (1 / 2) W M) := by
  simp only [compress, defect, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private theorem filter_gap_from_square_gap {P N : Weight r r} (hPs : P.IsSymm) (hN : N.PosSemidef)
    {c e R B D : ℝ} (hc : 0 < c) (he : 0 ≤ e) (he' : e ≤ 1) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hfloor : (P - c • (1 : Weight r r)).PosSemidef)
    (hNfloor : (N * N - (c / 2) ^ 2 • (1 : Weight r r)).PosSemidef)
    {F X : Weight r n} (hF : ∀ i j, |F i j| ≤ R) (hres : ∀ i j, |(P * F - X) i j| ≤ B * e)
    (hgap : ∀ i j, |(N * N - P * P) i j| ≤ D * e ^ 2) :
    N.PosDef ∧ ∀ i j, |(F - N⁻¹ * X) i j| ≤
      (r : ℝ) * ((c / 2)⁻¹ * ((r : ℝ) * (((r : ℝ) * D / c) * R) + B)) * e := by
  have hN' := posDef_of_square_floor hN (half_pos hc) hNfloor
  let C := (r : ℝ) * D / c
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have heSq : e ^ 2 ≤ e := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he' he
  have hDiff (i j : Fin r) : |(N - P) i j| ≤ C * e ^ 2 :=
    (square_root_sub_entry_le hPs hN hc (by positivity) hfloor hgap i j).trans_eq (by dsimp only [C]; ring)
  have hNres (i : Fin r) (j : Fin n) : |(N * F - X) i j| ≤ ((r : ℝ) * (C * R) + B) * e := by
    have hid : N * F - X = (N - P) * F + (P * F - X) := by rw [Matrix.sub_mul]; abel
    rw [hid, Matrix.add_apply]
    calc
      _ ≤ |((N - P) * F) i j| + |(P * F - X) i j| := abs_add_le _ _
      _ ≤ (r : ℝ) * ((C * e ^ 2) * R) + B * e := add_le_add (matrix_entry_abs_mul_le hDiff hF i j) (hres i j)
      _ = ((r : ℝ) * (C * R)) * e ^ 2 + B * e := by ring
      _ ≤ ((r : ℝ) * (C * R)) * e + B * e := add_le_add_right (mul_le_mul_of_nonneg_left heSq (by positivity)) _
      _ = _ := by ring
  refine ⟨hN', fun i j => ?_⟩
  have hId : F - N⁻¹ * X = N⁻¹ * (N * F - X) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left N F hN'.det_pos.ne'.isUnit]
  rw [hId]
  exact (matrix_entry_abs_mul_le (inverse_entry_le_of_square_floor hN' (half_pos hc) hNfloor) hNres i j).trans_eq
    (by dsimp only [C]; ring)

/-- At `τ = 1/2`, the projected feedforward weights obey the ideal equation determined by
`√(X Xᵀ)`, with an exponentially decaying perturbation in the original time. -/
theorem IsSolution.eventually_endpointSlowDynamics {κ : ℝ} (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse (1 / 2) M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let X := fun s => Vᵀ * W s
      let N := idealEndpointLateral (X t)
      let E := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) N
      N.PosDef ∧
        (∀ i j, HasDerivWithinAt (fun s => X s i j) ((idealSlowFeedforward A (X t) N + E) i j) (Ici 0) t) ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-t)) := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  let Dfull := defect (1 / 2) (W 0) (M 0)
  let D₀ := compress V Dfull
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDs : Dfull.IsSymm := by
    change Dfullᵀ = Dfull
    simp only [Dfull, defect, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMs]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  have hDcomp : (D₀ + dneg • (1 : Weight r r)).PosSemidef := by
    simpa only [D₀, compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef hD V
  let c := a / 2
  have hc : 0 < c := half_pos ha
  have hct : c < 2 * (1 / 2 : ℝ) * a := by dsimp only [c]; linarith only [ha]
  have hfloor := h.eventually_compress_kernel_lower hτ le_rfl ha.le hdn hct hAs hAfloor hD hK V hV hKV
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (-4 : ℝ) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp hbase
  have hSmall : ∀ᶠ t in atTop, dneg * Real.exp (-(4 * t)) < c ^ 2 - (c / 2) ^ 2 := by
    have hlim : Tendsto (fun t : ℝ => dneg * Real.exp (-(4 * t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDecay.const_mul dneg
    exact (tendsto_order.1 hlim).2 _ (by nlinarith only [sq_pos_of_pos hc])
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ le_rfl hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ le_rfl hA
  obtain ⟨B₂, hB₂, hVt⟩ := fixed_matrix_entry_abs_bound Vᵀ
  obtain ⟨B₃, hB₃, hres⟩ := h.compressed_filter_residual_entry_bound hτ le_rfl hκ hA hdom U V hU hV hproj
  obtain ⟨B₄, hB₄, hDabs⟩ := fixed_matrix_entry_abs_bound D₀
  obtain ⟨B₅, hB₅, hAabs⟩ := fixed_matrix_entry_abs_bound A
  let b := B₀ + 1
  let R := Real.sqrt (b / κ)
  let Fcap := (k : ℝ) * (B₂ * B₁)
  let gap := (d : ℝ) * R ^ 2 + B₄
  let C := (r : ℝ) * ((c / 2)⁻¹ * ((r : ℝ) * (((r : ℝ) * gap / c) * Fcap) + B₃))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hFc : 0 ≤ Fcap := by dsimp only [Fcap]; positivity
  have hgap₀ : 0 ≤ gap := by dsimp only [gap]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨2 * (n : ℝ) * (C * B₅), by positivity, ?_⟩
  filter_upwards [hfloor, hSmall, eventually_ge_atTop (0 : ℝ)] with t hfloor hSmall ht
  let X := Vᵀ * W t
  let F := Vᵀ * filters (W t) (M t)
  let P := compress V (M t)
  let N := idealEndpointLateral X
  let S := Vᵀ * M t * U
  let e := Real.exp (-t)
  let e₄ := Real.exp (-(4 * t))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have heSq : e ^ 2 = Real.exp (-(t / (1 / 2 : ℝ))) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he₄ : e₄ ≤ e ^ 2 := by
    rw [heSq]
    apply Real.exp_le_exp.mpr
    change -(4 * t) ≤ -(t / (1 / 2 : ℝ))
    linarith only [ht]
  have hM := (h t ht).1
  have hMs : (M t).IsSymm := by simpa using hM.isHermitian.eq
  have hPs : P.IsSymm := by
    change Pᵀ = P
    simp only [P, compress, Matrix.transpose_mul, Matrix.transpose_transpose, hMs.eq, Matrix.mul_assoc]
  have hMband : ∑ i, ∑ j, M t i j ^ 2 ≤ B₀ :=
    (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hM₀ t ht)
  have hVcap : (b • (1 : Weight r r) - P).PosSemidef := by
    simpa only [b, P, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hMband) V
  have hCross (i : Fin r) (j : Fin d) : |S i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR he₀)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), heSq]
    exact (h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hVcap i j).trans_eq (by ring)
  have hDproj : compress V (defect (1 / 2) (W t) (M t)) = e₄ • D₀ := by
    rw [h.endpoint_defect_eq hAs ht]
    simp only [e₄, D₀, Dfull, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hNpos : N.PosSemidef := (idealEndpointLateral_spec X).1
  have hN2 : N * N = P * P + S * Sᵀ + e₄ • D₀ := by
    calc
      _ = X * Xᵀ := (idealEndpointLateral_spec X).2
      _ = _ := by
        dsimp only [X]
        rw [endpoint_compressed_gram, compressed_square_eq U V hproj hMs, hDproj]
  have hNfloor : (N * N - (c / 2) ^ 2 • (1 : Weight r r)).PosSemidef := by
    have hGram : (S * Sᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose S
    have hsmall : 0 ≤ c ^ 2 - (c / 2) ^ 2 - e₄ * dneg := by
      change dneg * e₄ < c ^ 2 - (c / 2) ^ 2 at hSmall
      nlinarith only [hSmall]
    have he₄₀ : 0 ≤ e₄ := (Real.exp_pos _).le
    have hp := (((square_floor_of_floor hc hfloor).add hGram).add (psd_scale hDcomp he₄₀)).add
      (psd_scale (Matrix.PosSemidef.one : (1 : Weight r r).PosSemidef) hsmall)
    have heq : P * P - c ^ 2 • (1 : Weight r r) + S * Sᵀ + e₄ • (D₀ + dneg • 1) +
        (c ^ 2 - (c / 2) ^ 2 - e₄ * dneg) • 1 = N * N - (c / 2) ^ 2 • 1 := by
      rw [hN2, smul_add, smul_smul]
      module
    exact heq ▸ hp
  have hGap (i j : Fin r) : |(N * N - P * P) i j| ≤ gap * e ^ 2 := by
    have hs : N * N - P * P = S * Sᵀ + e₄ • D₀ := by rw [hN2]; abel
    rw [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hGram : |(S * Sᵀ) i j| ≤ ((d : ℝ) * R ^ 2) * e ^ 2 :=
      (matrix_entry_abs_mul_le hCross (fun a b => hCross b a) i j).trans_eq (by ring)
    have hd : |e₄ * D₀ i j| ≤ B₄ * e ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul he₄ (hDabs i j) (abs_nonneg _) (sq_nonneg e)).trans_eq (mul_comm _ _)
    exact ((abs_add_le _ _).trans (add_le_add hGram hd)).trans_eq (by dsimp only [gap]; ring)
  have hFcap (i : Fin r) (j : Fin n) : |F i j| ≤ Fcap := matrix_entry_abs_mul_le hVt (hF t ht) i j
  have hPraw (i : Fin r) (j : Fin n) : |(P * F - X) i j| ≤ B₃ * e := by
    simpa only [P, F, X, e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one] using hres t ht i j
  obtain ⟨hNpd, hApprox⟩ := filter_gap_from_square_gap hPs hNpos hc he₀ he₁ hFc hgap₀ hfloor hNfloor
    hFcap hPraw hGap
  exact ⟨hNpd, h.hasDerivWithinAt_projected_feedforward V N ht, feedforwardError_entry_bound hAabs hApprox⟩

end HebbianPCA
