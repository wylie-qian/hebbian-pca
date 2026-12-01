import HebbianPCA.FilterLimit
import Mathlib.Tactic.NoncommRing

/-! The square-root comparison and filter error in the compressed system. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

private theorem trace_transpose_mul_eq_sum {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (Xᵀ * Y) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem trace_pairing_sq_le {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (Xᵀ * Y) ^ 2 ≤ (∑ i, ∑ j, X i j ^ 2) * ∑ i, ∑ j, Y i j ^ 2 := by
  rw [trace_transpose_mul_eq_sum]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin a × Fin b))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simpa only [← Finset.univ_product_univ, Finset.sum_product] using h

private theorem trace_psd_nonneg {a : ℕ} {P : Weight a a} (hP : P.PosSemidef) : 0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hP.2 (Pi.single i 1)

/-- A spectral floor on `P` bounds the Frobenius difference of two positive square roots by
the difference of their squares. Matrix commutativity is unnecessary. -/
theorem sylvester_gap_frobenius_sq {P N : Weight r r} (hP : P.IsSymm) (hN : N.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hfloor : (P - c • (1 : Weight r r)).PosSemidef) :
    (∑ i, ∑ j, ((N - P) i j) ^ 2) ≤ (∑ i, ∑ j, ((N * N - P * P) i j) ^ 2) / c ^ 2 := by
  let D := N - P
  let E := N * N - P * P
  let x := ∑ i, ∑ j, D i j ^ 2
  let y := ∑ i, ∑ j, E i j ^ 2
  have hD : Dᵀ = D := by
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    simp only [D, Matrix.transpose_sub, hNs, hP.eq]
  have hE : E = N * D + D * P := by
    dsimp only [E, D]
    noncomm_ring
  have hcyc : Matrix.trace (Dᵀ * (D * P)) = Matrix.trace (Dᵀ * P * D) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle Dᵀ D P, Matrix.trace_mul_cycle P Dᵀ D, hD]
  have htrace : Matrix.trace (Dᵀ * E) = Matrix.trace (Dᵀ * N * D) + Matrix.trace (Dᵀ * P * D) := by
    rw [hE, Matrix.mul_add, Matrix.trace_add, hcyc, ← Matrix.mul_assoc]
  have hNtr : 0 ≤ Matrix.trace (Dᵀ * N * D) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_psd_nonneg (hN.conjTranspose_mul_mul_same D)
  have hPtr := trace_psd_nonneg (hfloor.conjTranspose_mul_mul_same D)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, trace_transpose_mul_eq_sum, ← pow_two] at hPtr
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hlow : c * x ≤ Matrix.trace (Dᵀ * E) := by
    change 0 ≤ _ - c * x at hPtr
    linarith only [htrace, hNtr, hPtr]
  have hcs : Matrix.trace (Dᵀ * E) ^ 2 ≤ x * y := trace_pairing_sq_le D E
  change x ≤ y / c ^ 2
  by_cases hxz : x = 0
  · rw [hxz]
    positivity
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hxz)
    have hsq := (pow_le_pow_left₀ (mul_nonneg hc.le hx) hlow 2).trans hcs
    apply (le_div_iff₀ (pow_pos hc 2)).2
    apply (mul_le_mul_iff_of_pos_right hxp).1
    calc
      x * c ^ 2 * x = (c * x) ^ 2 := by ring
      _ ≤ x * y := hsq
      _ = y * x := mul_comm _ _

/-- Compressing the square adds the Gram matrix of the off-diagonal block. -/
theorem compressed_square_eq (U : Weight k d) (V : Weight k r)
    (hproj : U * Uᵀ + V * Vᵀ = 1) {M : Weight k k} (hM : M.IsSymm) :
    compress V (M * M) = compress V M * compress V M + (Vᵀ * M * U) * (Vᵀ * M * U)ᵀ := by
  calc
    _ = Vᵀ * M * (V * Vᵀ + U * Uᵀ) * M * V := by
      rw [add_comm (V * Vᵀ), hproj, Matrix.mul_one, compress, Matrix.mul_assoc Vᵀ M M]
    _ = _ := by
      simp only [compress, Matrix.transpose_mul, hM.eq, Matrix.transpose_transpose,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem psd_scale {P : Weight r r} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change _ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, hP.isHermitian.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hP.2 x)

theorem square_floor_of_floor {P : Weight r r} {c : ℝ} (hc : 0 < c)
    (hP : (P - c • (1 : Weight r r)).PosSemidef) :
    (P * P - c ^ 2 • (1 : Weight r r)).PosSemidef := by
  let L := P - c • (1 : Weight r r)
  have hL : Lᴴ = L := hP.isHermitian.eq
  have hSq := Matrix.posSemidef_self_mul_conjTranspose L
  rw [hL] at hSq
  have hp := hSq.add (psd_scale hP (show 0 ≤ 2 * c by positivity))
  change (L * L + (2 * c) • L).PosSemidef at hp
  have he : L * L + (2 * c) • L = P * P - c ^ 2 • (1 : Weight r r) := by
    simp only [L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    module
  rwa [he] at hp

theorem posDef_of_square_floor {N : Weight r r} (hN : N.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef) : N.PosDef := by
  refine ⟨hN.1, fun v hv => ?_⟩
  by_contra! hneg
  have hzero := le_antisymm hneg (hN.2 v)
  have hmul := (hN.dotProduct_mulVec_zero_iff v).mp hzero
  have hp := hfloor.2 v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, hmul,
    Matrix.mulVec_zero, dotProduct_zero, zero_sub] at hp
  have hself : 0 < dotProduct v v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) ?_
    exact Ne.symm (mt dotProduct_self_eq_zero.mp hv)
  exact (not_lt_of_ge hp) (neg_neg_of_pos (mul_pos (pow_pos hc 2) hself))

theorem inverse_entry_le_of_square_floor {N : Weight r r} (hN : N.PosDef) {c : ℝ} (hc : 0 < c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef) (i j : Fin r) : |N⁻¹ i j| ≤ c⁻¹ := by
  let J := N⁻¹
  have hJh : Jᴴ = J := hN.inv.isHermitian.eq
  have hJs : Jᵀ = J := by simpa using hJh
  have hdet := hN.det_pos.ne'.isUnit
  have hId : J * (N * N) * J = 1 := by
    exact (congrArg (fun M : Weight r r => M * N⁻¹) (Matrix.nonsing_inv_mul_cancel_left N N hdet)).trans
      (Matrix.mul_nonsing_inv N hdet)
  have hs : ((1 : Weight r r) - c ^ 2 • (J * J)).PosSemidef := by
    have hp := hfloor.conjTranspose_mul_mul_same J
    simpa only [hJh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hId] using hp
  have hdiag := hs.2 (Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, sub_nonneg] at hdiag
  have hGram : (J * J) j j = ∑ l, J l j ^ 2 := by
    calc
      _ = (Jᵀ * J) j j := by rw [hJs]
      _ = _ := by simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  rw [hGram] at hdiag
  have hentry : J i j ^ 2 ≤ ∑ l, J l j ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (J l j)) (Finset.mem_univ i)
  apply abs_le_of_sq_le_sq _ (inv_nonneg.mpr hc.le)
  rw [inv_pow, ← one_div (c ^ 2)]
  apply (le_div_iff₀ (pow_pos hc 2)).2
  change J i j ^ 2 * c ^ 2 ≤ 1
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hentry (sq_nonneg c)).trans hdiag

theorem square_root_sub_entry_le {P N : Weight r r} (hP : P.IsSymm) (hN : N.PosSemidef)
    {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hfloor : (P - c • (1 : Weight r r)).PosSemidef)
    (hgap : ∀ i j, |(N * N - P * P) i j| ≤ D) (i j : Fin r) :
    |(N - P) i j| ≤ (r : ℝ) * D / c := by
  have hsum : (∑ a, ∑ b, (N * N - P * P) a b ^ 2) ≤ (r : ℝ) ^ 2 * D ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, D ^ 2 := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => by
          rw [← sq_abs ((N * N - P * P) a b)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgap a b) 2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ∑ a, ∑ b, (N - P) a b ^ 2 := entry_sq_le_frobenius_sq (N - P) i j
    _ ≤ (∑ a, ∑ b, (N * N - P * P) a b ^ 2) / c ^ 2 :=
      sylvester_gap_frobenius_sq hP hN hc hfloor
    _ ≤ (r : ℝ) ^ 2 * D ^ 2 / c ^ 2 := div_le_div_of_nonneg_right hsum (sq_nonneg c)
    _ = _ := by ring

/-- The positive semidefinite square root of the compressed lateral square. -/
noncomputable def compressedGramRoot (V : Weight k r) (M : Weight k k) : Weight r r := by
  classical
  exact if h : (compress V (M * M)).PosSemidef then h.sqrt else 0

theorem compressedGramRoot_spec (V : Weight k r) {M : Weight k k} (hM : M.PosDef) :
    (compressedGramRoot V M).PosSemidef ∧
      compressedGramRoot V M * compressedGramRoot V M = compress V (M * M) := by
  have hSq : (M * M).PosSemidef := by
    simpa only [hM.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose M
  have hP := compress_posSemidef hSq V
  rw [compressedGramRoot, dif_pos hP]
  exact ⟨hP.posSemidef_sqrt, by simpa only [pow_two] using hP.sq_sqrt⟩

/-- The original compressed filter differs from the square-root model's filter by an
exponentially decaying error once the compressed lateral matrix has a positive floor. -/
theorem IsSolution.eventually_compressedGramRoot_filter_error_of_floor {τ κ c : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) (hc : 0 < c)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1)
    (hfloor : ∀ᶠ t in atTop, (compress V (M t) - c • (1 : Weight r r)).PosSemidef) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let N := compressedGramRoot V (M t)
      N.PosDef ∧ ∀ i j,
        |(Vᵀ * filters (W t) (M t) - N⁻¹ * (Vᵀ * W t)) i j| ≤ B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ hhalf hA
  obtain ⟨B₂, hB₂, hVt⟩ := fixed_matrix_entry_abs_bound Vᵀ
  obtain ⟨B₃, hB₃, hres⟩ := h.compressed_filter_residual_entry_bound hτ hhalf hκ hA hdom U V hU hV hproj
  let b := B₀ + 1
  let R := Real.sqrt (b / κ)
  let D := (r : ℝ) * ((d : ℝ) * R ^ 2) / c
  let Fcap := (k : ℝ) * (B₂ * B₁)
  let L := (r : ℝ) * (D * Fcap) + B₃
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hFcap : 0 ≤ Fcap := by dsimp only [Fcap]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨(r : ℝ) * (c⁻¹ * L), by positivity, ?_⟩
  filter_upwards [hfloor, eventually_ge_atTop (0 : ℝ)] with t hfloor ht
  let P := compress V (M t)
  let N := compressedGramRoot V (M t)
  let F := Vᵀ * filters (W t) (M t)
  let X := Vᵀ * W t
  let S := Vᵀ * M t * U
  let e := Real.exp (-(t / (2 * τ)))
  have hM := (h t ht).1
  have hMs : (M t).IsSymm := by simpa using hM.isHermitian.eq
  have hPs : P.IsSymm := by
    change Pᵀ = P
    simp only [P, compress, Matrix.transpose_mul, Matrix.transpose_transpose, hMs.eq, Matrix.mul_assoc]
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (by positivity)))
  have heSq : e ^ 2 ≤ e := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he₁ he₀
  have he : e ^ 2 = Real.exp (-(t / τ)) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp [hτ.ne']
    ring
  have hB : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B₀ :=
    (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hM₀ t ht)
  have hcap : (b • (1 : Weight r r) - P).PosSemidef := by
    simpa only [b, P, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hB) V
  have hcross (i : Fin r) (j : Fin d) : |S i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR he₀)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), he]
    exact (h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j).trans_eq (by ring)
  obtain ⟨hNp, hN2⟩ := compressedGramRoot_spec V hM
  have hN2 : N * N = P * P + S * Sᵀ := hN2.trans (compressed_square_eq U V hproj hMs)
  have hgap : N * N - P * P = S * Sᵀ := by rw [hN2]; abel
  have hNfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef := by
    have hGram : (S * Sᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose S
    have hs := (square_floor_of_floor hc hfloor).add hGram
    have hs' : P * P - c ^ 2 • (1 : Weight r r) + S * Sᵀ = N * N - c ^ 2 • 1 := by rw [hN2]; abel
    rwa [hs'] at hs
  have hNp' := posDef_of_square_floor hNp hc hNfloor
  refine ⟨hNp', fun i j => ?_⟩
  have hMatGap (i j : Fin r) : |(N * N - P * P) i j| ≤ ((d : ℝ) * R ^ 2) * e ^ 2 := by
    rw [hgap]
    exact (matrix_entry_abs_mul_le hcross (fun a b => hcross b a) i j).trans_eq (by ring)
  have hDiff (i j : Fin r) : |(N - P) i j| ≤ D * e ^ 2 := by
    exact (square_root_sub_entry_le hPs hNp hc (by positivity) hfloor hMatGap i j).trans_eq
      (by dsimp only [D]; ring)
  have hFcap' (i : Fin r) (j : Fin n) : |F i j| ≤ Fcap :=
    matrix_entry_abs_mul_le hVt (hF t ht) i j
  have hNres (i : Fin r) (j : Fin n) : |(N * F - X) i j| ≤ L * e := by
    have hid : N * F - X = (N - P) * F + (P * F - X) := by rw [Matrix.sub_mul]; abel
    rw [hid, Matrix.add_apply]
    calc
      _ ≤ |((N - P) * F) i j| + |(P * F - X) i j| := abs_add_le _ _
      _ ≤ (r : ℝ) * ((D * e ^ 2) * Fcap) + B₃ * e :=
        add_le_add (matrix_entry_abs_mul_le hDiff hFcap' i j) (hres t ht i j)
      _ = ((r : ℝ) * (D * Fcap)) * e ^ 2 + B₃ * e := by ring
      _ ≤ ((r : ℝ) * (D * Fcap)) * e + B₃ * e :=
        add_le_add_right (mul_le_mul_of_nonneg_left heSq (by positivity)) _
      _ = L * e := by dsimp only [L]; ring
  have hId : F - N⁻¹ * X = N⁻¹ * (N * F - X) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left N F hNp'.det_pos.ne'.isUnit]
  change |(F - N⁻¹ * X) i j| ≤ (r : ℝ) * (c⁻¹ * L) * e
  rw [hId]
  exact (matrix_entry_abs_mul_le (inverse_entry_le_of_square_floor hNp' hc hNfloor) hNres i j).trans_eq
    (by ring)

/-- The true solution has the exponentially small compressed filter error in complementary
range and kernel frames of the limiting scaled inverse. -/
theorem IsSolution.eventually_compressedGramRoot_filter_error {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let N := compressedGramRoot V (M t)
      N.PosDef ∧ ∀ i j,
        |(Vᵀ * filters (W t) (M t) - N⁻¹ * (Vᵀ * W t)) i j| ≤ B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDs : (defect τ (W 0) (M 0)).IsSymm := by
    change _ᵀ = _
    simp only [defect, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, hMs]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  have hc : 0 < τ * a := mul_pos hτ ha
  have hct : τ * a < 2 * τ * a := by nlinarith only [hc]
  have hfloor := h.eventually_compress_kernel_lower hτ hhalf ha.le hdn hct hAs hAfloor hD hK V hV hKV
  exact h.eventually_compressedGramRoot_filter_error_of_floor hτ hhalf hκ hc hA hdom U V hU hV hproj hfloor

/-- The square root used in the perturbation estimate is the square root specified by the
projected feedforward weights and the normalized defect. -/
theorem compressedGramRoot_sq_in_coordinates {τ : ℝ} (hε : 1 - 2 * τ ≠ 0)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    let X := Vᵀ * W
    let T := compress V (normalizedDefect τ W M)
    let N := compressedGramRoot V M
    (2 * τ) • (N * N) = X * Xᵀ - (1 - 2 * τ) • T := by
  dsimp only
  rw [(compressedGramRoot_spec V hM).2]
  have heq : (1 - 2 * τ) • compress V (normalizedDefect τ W M) = compress V (defect τ W M) := by
    calc
      _ = Vᵀ * ((1 - 2 * τ) • normalizedDefect τ W M) * V := by
        simp only [compress, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [smul_normalizedDefect hε W M, compress]
  rw [heq]
  simp only [compress, defect, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  module

end HebbianPCA
