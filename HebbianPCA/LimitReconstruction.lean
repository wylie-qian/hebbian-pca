import HebbianPCA.BoundaryField
import HebbianPCA.SlowDynamics

/-! Reconstruction of the original and rescaled limits from convergence in the kernel frame. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

private theorem tendsto_matrix_mul {a b c : ℕ} {X : ℝ → Weight a b} {Y : ℝ → Weight b c}
    {P : Weight a b} {Q : Weight b c} (hX : Tendsto X atTop (𝓝 P)) (hY : Tendsto Y atTop (𝓝 Q)) :
    Tendsto (fun t => X t * Y t) atTop (𝓝 (P * Q)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum Finset.univ fun l _ =>
    ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hX) i)) l).mul ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hY) l)) j)

private theorem tendsto_matrix_left_mul {a b c : ℕ} (L : Weight a b) {Y : ℝ → Weight b c}
    {Q : Weight b c} (hY : Tendsto Y atTop (𝓝 Q)) :
    Tendsto (fun t => L * Y t) atTop (𝓝 (L * Q)) := by
  exact tendsto_matrix_mul (show Tendsto (fun _ : ℝ => L) atTop (𝓝 L) from tendsto_const_nhds) hY

private theorem tendsto_matrix_right_mul {a b c : ℕ} (R : Weight b c) {X : ℝ → Weight a b}
    {P : Weight a b} (hX : Tendsto X atTop (𝓝 P)) :
    Tendsto (fun t => X t * R) atTop (𝓝 (P * R)) := by
  exact tendsto_matrix_mul hX (show Tendsto (fun _ : ℝ => R) atTop (𝓝 R) from tendsto_const_nhds)

private theorem tendsto_matrix_transpose {a b : ℕ} {X : ℝ → Weight a b} {P : Weight a b}
    (hX : Tendsto X atTop (𝓝 P)) : Tendsto (fun t => (X t)ᵀ) atTop (𝓝 Pᵀ) :=
  (continuous_id.matrix_transpose.tendsto P).comp hX

private theorem tendsto_matrix_inv {a : ℕ} {X : ℝ → Weight a a} {P : Weight a a}
    (hX : Tendsto X atTop (𝓝 P)) (hP : P.PosDef) : Tendsto (fun t => (X t)⁻¹) atTop (𝓝 P⁻¹) := by
  have hi : ContinuousAt Ring.inverse P.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hP.det_pos.ne'
  exact (continuousAt_matrix_inv P hi).tendsto.comp hX

private theorem tendsto_exp_clock {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)

private theorem tendsto_originalTime {τ : ℝ} (hτ : 0 < τ) : Tendsto (originalTime τ) atTop atTop :=
  Filter.Tendsto.const_mul_atTop hτ Real.tendsto_log_atTop

private theorem tendsto_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-(t / a))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.exp_neg] using tendsto_inv_atTop_zero.comp (tendsto_exp_clock ha)

private theorem lateral_eq_mul_filters {τ : ℝ} {A : Weight n n} {W : ℝ → Weight k n}
    {M : ℝ → Weight k k} (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    M t * filters (W t) (M t) = W t :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (h t ht).1.det_pos.ne'.isUnit

private theorem tendsto_psd_of_squared_limit {N : ℝ → Weight r r} {P : Weight r r} (hP : P.PosDef)
    (hN : ∀ᶠ t in atTop, (N t).PosSemidef)
    (hsquare : Tendsto (fun t => N t * N t) atTop (𝓝 (P * P))) : Tendsto N atTop (𝓝 P) := by
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hP
  have hPs : P.IsSymm := by simpa using hP.isHermitian.eq
  let E := fun t => N t * N t - P * P
  let e := fun t => ∑ i, ∑ j, E t i j ^ 2
  have hconst : Tendsto (fun _ : ℝ => P * P) atTop (𝓝 (P * P)) := tendsto_const_nhds
  have hE : Tendsto E atTop (𝓝 0) := by simpa only [E, sub_self] using hsquare.sub hconst
  have hNorm : Continuous (fun Z : Weight r r => ∑ i, ∑ j, Z i j ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (continuous_apply_apply i j).pow 2
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Matrix.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
      using (hNorm.tendsto (0 : Weight r r)).comp hE
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 he).2 (ε ^ 2 * c ^ 2) (by positivity)
  have hevent : ∀ᶠ t in atTop, dist (N t i j) (P i j) < ε := by
    filter_upwards [hN, hsmall] with t hp ht
    rw [Real.dist_eq]
    apply abs_lt_of_sq_lt_sq _ hε.le
    change (N t - P) i j ^ 2 < ε ^ 2
    calc
      _ ≤ ∑ a, ∑ b, (N t - P) a b ^ 2 := entry_sq_le_frobenius_sq (N t - P) i j
      _ ≤ e t / c ^ 2 := sylvester_gap_frobenius_sq hPs hp hc hfloor
      _ < ε ^ 2 := (div_lt_iff₀ (pow_pos hc 2)).mpr ht
  exact eventually_atTop.1 hevent

/-- If the limiting scaled inverse is positive definite, every original weight and filter
vanishes. This is the case with no surviving kernel-frame directions. -/
theorem IsSolution.full_collapse_of_scaledInverse_limit_posDef {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hKp : Klimit.PosDef) :
    Tendsto W atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 0) ∧
      Tendsto (fun t => filters (W t) (M t)) atTop (𝓝 0) ∧
      Tendsto (weightedFilters τ C W M) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hcap⟩ := exists_posSemidef_sub_smul_one_of_posDef hKp
  have hcap' : (Klimit - κ • ((1 : Weight k k) * (1 : Weight k k)ᵀ)).PosSemidef := by
    simpa only [Matrix.transpose_one, Matrix.mul_one] using hcap
  have hF : Tendsto (fun t => filters (W t) (M t)) atTop (𝓝 0) := by
    simpa only [Matrix.transpose_one, Matrix.one_mul] using
      h.rangeFrame_transpose_mul_filters_tendsto_zero hτ hhalf hκ hA hC hCs hK (1 : Weight k k) hcap'
  have hG : Tendsto (weightedFilters τ C W M) atTop (𝓝 0) := by
    simpa only [weightedFilters, Function.comp_def, Matrix.zero_mul] using
      tendsto_matrix_right_mul C (hF.comp (tendsto_originalTime hτ))
  let K := fun t : ℝ => scaledInverse τ M (Real.exp (t / τ))
  let μ := fun t : ℝ => (Real.exp (t / τ))⁻¹
  have hKi : Tendsto (fun t => (K t)⁻¹) atTop (𝓝 Klimit⁻¹) :=
    tendsto_matrix_inv (hK.comp (tendsto_exp_clock hτ)) hKp
  have hμ : Tendsto μ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_exp_clock hτ)
  have hμI : Tendsto (fun t => μ t • (1 : Weight k k)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hμ.smul (show Tendsto (fun _ : ℝ => (1 : Weight k k)) atTop (𝓝 1) from tendsto_const_nhds)
  have hM : Tendsto M atTop (𝓝 0) := by
    have hh : Tendsto (fun t => (K t)⁻¹ * (μ t • (1 : Weight k k))) atTop (𝓝 0) := by
      simpa only [Matrix.mul_zero] using tendsto_matrix_mul hKi hμI
    refine hh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    have hu : 1 ≤ Real.exp (t / τ) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonneg ht hτ.le
    have hmul : K t * M t = μ t • (1 : Weight k k) := by
      simpa only [K, μ, originalTime_exp hτ.ne'] using h.scaledInverse_mul_lateral hτ.le hu
    rw [← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ (h.scaledInverse_posDef hτ.le hu).det_pos.ne'.isUnit]
  have hW : Tendsto W atTop (𝓝 0) := by
    have hh : Tendsto (fun t => M t * filters (W t) (M t)) atTop (𝓝 0) := by
      simpa only [Matrix.zero_mul] using tendsto_matrix_mul hM hF
    exact hh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => lateral_eq_mul_filters h ht)
  exact ⟨hW, hM, hF, hG⟩

private theorem tendsto_matrix_zero_of_sq_le {a b : ℕ} {X : ℝ → Weight a b} {p : ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hX : ∀ᶠ t in atTop, ∀ i j, X t i j ^ 2 ≤ p t) :
    Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 hp).2 (ε ^ 2) (by positivity)
  have he : ∀ᶠ t in atTop, dist (X t i j) 0 < ε := by
    filter_upwards [hX, hsmall] with t hx hsmall
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq ((hx i j).trans_lt hsmall) hε.le
  exact eventually_atTop.1 he

private theorem tendsto_matrix_zero_of_abs_le {a b : ℕ} {X : ℝ → Weight a b} {p : ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hX : ∀ᶠ t in atTop, ∀ i j, |X t i j| ≤ p t) :
    Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 hp).2 ε hε
  have he : ∀ᶠ t in atTop, dist (X t i j) 0 < ε := by
    filter_upwards [hX, hsmall] with t hx hsmall
    rw [Real.dist_eq, sub_zero]
    exact (hx i j).trans_lt hsmall
  exact eventually_atTop.1 he

private theorem tendsto_lateral_range_blocks {τ κ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    Tendsto (fun t => Vᵀ * M t * U) atTop (𝓝 0) ∧
      Tendsto (fun t => M t * U) atTop (𝓝 0) := by
  let μ := fun t : ℝ => Real.exp (-(t / τ)) / κ
  have hμ : Tendsto μ atTop (𝓝 0) := by simpa only [zero_div] using (tendsto_decay hτ).div_const κ
  have hUU : Tendsto (fun t => compress U (M t)) atTop (𝓝 0) := by
    apply tendsto_matrix_zero_of_sq_le (p := fun t => μ t ^ 2)
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hμ.pow 2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      intro i j
      have hcap := h.compress_range_le hτ hκ U hdom hU ht
      have hμ' : 0 ≤ μ t := div_nonneg (Real.exp_pos _).le hκ.le
      simpa only [pow_two, μ, compress] using
        HebbianPCA.cross_block_entry_sq_le (h t ht).1.posSemidef U U hμ' hcap hcap i j
  obtain ⟨B, hB, hWB⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  let b := B + 1
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hVU : Tendsto (fun t => Vᵀ * M t * U) atTop (𝓝 0) := by
    apply tendsto_matrix_zero_of_sq_le (p := fun t => b * μ t)
    · simpa only [mul_zero] using hμ.const_mul b
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      intro i j
      have hB' : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B :=
        (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hWB t ht)
      have hcap : (b • (1 : Weight r r) - compress V (M t)).PosSemidef := by
        simpa only [b, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound (h t ht).1 hB') V
      exact h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j
  refine ⟨hVU, ?_⟩
  have hsum : Tendsto (fun t => U * compress U (M t) + V * (Vᵀ * M t * U)) atTop (𝓝 0) := by
    simpa only [Matrix.mul_zero, add_zero] using
      (tendsto_matrix_left_mul U hUU).add (tendsto_matrix_left_mul V hVU)
  refine hsum.congr' (Eventually.of_forall fun t => ?_)
  calc
    _ = (U * Uᵀ + V * Vᵀ) * M t * U := by simp only [compress, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hproj, Matrix.one_mul]

private theorem tendsto_lateral_of_frame_limits {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (U : Weight k d) (V : Weight k r) (hproj : U * Uᵀ + V * Vᵀ = 1)
    (hMU : Tendsto (fun t => M t * U) atTop (𝓝 0)) {Nlimit : Weight r r}
    (hP : Tendsto (fun t => compress V (M t)) atTop (𝓝 Nlimit)) :
    Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) := by
  have hUM : Tendsto (fun t => Uᵀ * M t) atTop (𝓝 0) := by
    have ht := tendsto_matrix_transpose hMU
    simp only [Matrix.transpose_zero] at ht
    refine ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    have hM : (M t)ᵀ = M t := by simpa using (h t ht).1.isHermitian.eq
    rw [Matrix.transpose_mul, hM]
  have hUleft := tendsto_matrix_left_mul U hUM
  have hMUr := tendsto_matrix_right_mul Uᵀ hMU
  have hMUV := tendsto_matrix_right_mul (V * Vᵀ) hUleft
  have hVV := tendsto_matrix_right_mul Vᵀ (tendsto_matrix_left_mul V hP)
  have h := (hMUr.add hMUV).add hVV
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  calc
    _ = M t * (U * Uᵀ) + (U * Uᵀ + V * Vᵀ) * M t * (V * Vᵀ) := by
      simp only [compress, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    _ = _ := by rw [hproj, Matrix.one_mul, ← Matrix.mul_add, hproj, Matrix.mul_one]

/-- A limit of the projected weights and compressed lateral square gives a single limit of each
original matrix and of the covariance-weighted filters in the rescaled time. -/
theorem IsSolution.reconstruct_limits_of_projected_gram_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {Xlimit : Weight r n} {Nlimit : Weight r r} (hNlimit : Nlimit.PosDef)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hM2 : Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit))) :
    let F := V * (Nlimit⁻¹ * Xlimit)
    Tendsto W atTop (𝓝 (V * Xlimit)) ∧ Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) ∧
      Tendsto (fun t => filters (W t) (M t)) atTop (𝓝 F) ∧
      Tendsto (weightedFilters τ C W M) atTop (𝓝 (F * C)) := by
  dsimp only
  let P := fun t => compress V (M t)
  let N := fun t => compressedGramRoot V (M t)
  let S := fun t => Vᵀ * M t * U
  let X := fun t => Vᵀ * W t
  let F := fun t => filters (W t) (M t)
  let Flimit := V * (Nlimit⁻¹ * Xlimit)
  obtain ⟨hS, hMU⟩ := tendsto_lateral_range_blocks hτ hhalf hκ hA.posSemidef h hdom U V hU hV hproj
  have hSsq : Tendsto (fun t => S t * (S t)ᵀ) atTop (𝓝 0) := by
    simpa only [Matrix.transpose_zero, Matrix.zero_mul] using tendsto_matrix_mul hS (tendsto_matrix_transpose hS)
  have hP2 : Tendsto (fun t => P t * P t) atTop (𝓝 (Nlimit * Nlimit)) := by
    have hsub : Tendsto (fun t => compress V (M t * M t) - S t * (S t)ᵀ) atTop (𝓝 (Nlimit * Nlimit)) := by
      simpa only [sub_zero] using hM2.sub hSsq
    refine hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    have hM : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
    rw [compressed_square_eq U V hproj hM, sub_eq_iff_eq_add]
  have hP : Tendsto P atTop (𝓝 Nlimit) := tendsto_psd_of_squared_limit hNlimit
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => compress_posSemidef (h t ht).1.posSemidef V) hP2
  have hN2 : Tendsto (fun t => N t * N t) atTop (𝓝 (Nlimit * Nlimit)) :=
    hM2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (compressedGramRoot_spec V (h _ ht).1).2.symm)
  have hN : Tendsto N atTop (𝓝 Nlimit) := tendsto_psd_of_squared_limit hNlimit
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (compressedGramRoot_spec V (h _ ht).1).1) hN2
  have hM : Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) := tendsto_lateral_of_frame_limits h U V hproj hMU hP
  obtain ⟨B, _, hErr⟩ := h.eventually_compressedGramRoot_filter_error hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  have hErrLim : Tendsto (fun t => Vᵀ * F t - (N t)⁻¹ * X t) atTop (𝓝 0) :=
    tendsto_matrix_zero_of_abs_le
      (by simpa only [mul_zero] using (tendsto_decay (show 0 < 2 * τ by positivity)).const_mul B)
      (hErr.mono fun _ hv => hv.2)
  have hFV : Tendsto (fun t => Vᵀ * F t) atTop (𝓝 (Nlimit⁻¹ * Xlimit)) := by
    have hz := hErrLim.add (tendsto_matrix_mul (tendsto_matrix_inv hN hNlimit) hX)
    change Tendsto (fun t => Vᵀ * F t - (N t)⁻¹ * X t + (N t)⁻¹ * X t) atTop
      (𝓝 (0 + Nlimit⁻¹ * Xlimit)) at hz
    simpa only [sub_add_cancel, zero_add] using hz
  have hFU := h.rangeFrame_transpose_mul_filters_tendsto_zero hτ hhalf hκ hA hC hCs hK U hU
  have hF : Tendsto F atTop (𝓝 Flimit) := by
    have hz : Tendsto (fun t => U * (Uᵀ * F t) + V * (Vᵀ * F t)) atTop (𝓝 Flimit) := by
      simpa only [Matrix.mul_zero, zero_add, Flimit] using
        (tendsto_matrix_left_mul U hFU).add (tendsto_matrix_left_mul V hFV)
    refine hz.congr' (Eventually.of_forall fun t => ?_)
    rw [← Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc V Vᵀ, ← Matrix.add_mul, hproj, Matrix.one_mul]
  have hW : Tendsto W atTop (𝓝 (V * Xlimit)) := by
    have he : (V * Nlimit * Vᵀ) * Flimit = V * Xlimit := by
      simp only [Flimit, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
        Matrix.mul_nonsing_inv_cancel_left Nlimit Xlimit hNlimit.det_pos.ne'.isUnit]
    have hh : Tendsto (fun t => M t * F t) atTop (𝓝 (V * Xlimit)) := by
      simpa only [he] using tendsto_matrix_mul hM hF
    exact hh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => lateral_eq_mul_filters h ht)
  have hG : Tendsto (weightedFilters τ C W M) atTop (𝓝 (Flimit * C)) :=
    tendsto_matrix_right_mul C (hF.comp (tendsto_originalTime hτ))
  exact ⟨hW, hM, hF, hG⟩

/-- An orthonormal kernel frame that fills the output space lifts a compressed equilibrium
to an equilibrium of the original nonsingular equations. -/
theorem lift_isEquilibrium {τ : ℝ} {A : Weight n n} (V : Weight k r)
    (hV : Vᵀ * V = 1) (hComplete : V * Vᵀ = 1) {X : Weight r n} {N : Weight r r}
    (hN : N.PosDef) (hXA : X * A = N * X) (hGram : X * Xᵀ = N * N) :
    IsEquilibrium τ A (V * X, V * N * Vᵀ) := by
  let W := V * X
  let M := V * N * Vᵀ
  let F := V * (N⁻¹ * X)
  have hM : M.PosDef := by
    have hm := hN.posSemidef.mul_mul_conjTranspose_same V
    refine ⟨by simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hm.1, ?_⟩
    intro v hv
    have hv' : Vᵀ *ᵥ v ≠ 0 := by
      intro hz
      have he : V *ᵥ (Vᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hComplete, Matrix.one_mulVec]
      rw [hz, Matrix.mulVec_zero] at he
      exact hv he.symm
    have hvec : v ᵥ* V = Vᵀ *ᵥ v := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Vᵀ v
    simp only [star_trivial, M, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec, ← Matrix.mulVec_mulVec]
    simpa only [star_trivial] using hN.2 (Vᵀ *ᵥ v) hv'
  have hMF : M * F = W := by
    simp only [M, F, W, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit]
  have hF : filters W M = F := by
    change M⁻¹ * W = F
    rw [← hMF, Matrix.nonsing_inv_mul_cancel_left M F hM.det_pos.ne'.isUnit]
  have hFA : F * A = W := by
    simp only [F, W, Matrix.mul_assoc]
    rw [hXA, Matrix.nonsing_inv_mul_cancel_left N X hN.det_pos.ne'.isUnit]
  have hNi : N⁻¹ᵀ = N⁻¹ := by simpa using hN.inv.isHermitian.eq
  have hFF : (N⁻¹ * X) * (N⁻¹ * X)ᵀ = 1 := by
    have hd := hN.det_pos.ne'.isUnit
    rw [Matrix.transpose_mul, hNi, Matrix.mul_assoc N⁻¹ X, ← Matrix.mul_assoc X Xᵀ,
      hGram, Matrix.mul_assoc N N N⁻¹, Matrix.nonsing_inv_mul_cancel_left N _ hd,
      Matrix.mul_nonsing_inv N hd]
  have hFG : F * Fᵀ = 1 := by
    change (V * (N⁻¹ * X)) * (V * (N⁻¹ * X))ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc V (N⁻¹ * X), ← Matrix.mul_assoc (N⁻¹ * X),
      hFF, Matrix.one_mul, hComplete]
  have hMi : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hCov : M⁻¹ * W * A * Wᵀ * M⁻¹ = F * A * Fᵀ := by
    rw [← hF]
    simp only [filters, Matrix.transpose_mul, hMi, Matrix.mul_assoc]
  change IsEquilibrium τ A (W, M)
  refine ⟨hM, ?_, ?_⟩
  · rw [rhsW, hF, hFA, sub_self, smul_zero]
  · rw [rhsM, hCov, hFA, ← hMF, Matrix.mul_assoc M F Fᵀ, hFG, Matrix.mul_one, sub_self, smul_zero]

private theorem complete_kernel_frame_of_zero {κ : ℝ} (hκ : 0 < κ)
    (U : Weight k d) (V : Weight k r) (hU : ((0 : Weight k k) - κ • (U * Uᵀ)).PosSemidef)
    (hproj : U * Uᵀ + V * Vᵀ = 1) : V * Vᵀ = 1 := by
  let P := U * Uᵀ
  have hP : P.PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose U
  have hzero (x : Fin k → ℝ) : P *ᵥ x = 0 := by
    apply (hP.dotProduct_mulVec_zero_iff x).mp
    have hnonneg := hP.2 x
    have hcomp := hU.2 x
    change 0 ≤ dotProduct (star x) (((0 : Weight k k) - κ • P) *ᵥ x) at hcomp
    simp only [zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec_assoc, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, neg_nonneg] at hcomp
    exact le_antisymm (le_of_not_gt (fun hx => (not_lt_of_ge hcomp) (mul_pos hκ hx))) hnonneg
  have hp : P = 0 := by
    ext i j
    have hx := congrFun (hzero (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.transpose_apply, Pi.zero_apply] using hx
  change P + V * Vᵀ = 1 at hproj
  rwa [hp, zero_add] at hproj

private theorem extendedTrajectory_tends_to_parts {τ : ℝ} {C : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} {Klimit : Weight k k} {Glimit : Weight k n}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hG : Tendsto (weightedFilters τ C W M) atTop (𝓝 Glimit)) :
    Tendsto (extendedTrajectory τ C W M) atTop (𝓝 ((Glimit, fun ij => Klimit ij.1.1 ij.1.2), 0)) := by
  have hup : Tendsto (fun (u : ℝ) (ij : UpperTriangular k) => scaledInverse τ M u ij.1.1 ij.1.2)
      atTop (𝓝 (fun ij => Klimit ij.1.1 ij.1.2)) :=
    tendsto_pi_nhds.2 fun ij => (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hK) ij.1.1)) ij.1.2
  simpa only [extendedTrajectory, nhds_prod_eq] using (hG.prodMk hup).prodMk
    (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))

/-- If the compressed limit is critical, the reconstructed limit is either an original
equilibrium or a stationary point on the singular face of the polynomial extension. -/
theorem IsSolution.limit_equilibrium_or_boundary_of_projected_gram_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hKpsd : Klimit.PosSemidef) (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {Xlimit : Weight r n} {Nlimit : Weight r r} (hNlimit : Nlimit.PosDef)
    (hXA : Xlimit * A = Nlimit * Xlimit) (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hM2 : Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit))) :
    (IsEquilibrium τ A (V * Xlimit, V * Nlimit * Vᵀ) ∧
      Tendsto (fun t => (W t, M t)) atTop (𝓝 (V * Xlimit, V * Nlimit * Vᵀ))) ∨
    ∃ p : ExtendedCoordinates k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) ∧
      p.2 = 0 ∧ (symOf p.1.2).PosSemidef ∧ symOf p.1.2 ≠ 0 ∧
      symOf p.1.2 * Matrix.of p.1.1 = 0 ∧ extendedField (2 * τ) A p = 0 := by
  obtain ⟨hW, hM, _, hG⟩ := h.reconstruct_limits_of_projected_gram_limit hτ hhalf hκ hA hC hCs
    hK hdom U V hU hV hKV hproj hNlimit hX hM2
  by_cases hz : Klimit = 0
  · have hU0 : ((0 : Weight k k) - κ • (U * Uᵀ)).PosSemidef := hz ▸ hU
    have hComplete := complete_kernel_frame_of_zero hκ U V hU0 hproj
    exact Or.inl ⟨lift_isEquilibrium V hV hComplete hNlimit hXA hGram,
      by simpa only [nhds_prod_eq] using hW.prodMk hM⟩
  · let Glimit := (V * (Nlimit⁻¹ * Xlimit)) * C
    let p : ExtendedCoordinates k n := ((Glimit, fun ij => Klimit ij.1.1 ij.1.2), 0)
    have hKs : Klimit.IsSymm := by simpa using hKpsd.isHermitian.eq
    have hk : symOf p.1.2 = Klimit := symOf_restrict_upper hKs
    have hKG : symOf p.1.2 * Matrix.of p.1.1 = 0 := by
      change symOf p.1.2 * Glimit = 0
      rw [hk]
      dsimp only [Glimit]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Klimit V, hKV, Matrix.zero_mul, Matrix.zero_mul]
    exact Or.inr ⟨p, extendedTrajectory_tends_to_parts hK hG, rfl, hk ▸ hKpsd, hk ▸ hz, hKG,
      extendedField_eq_zero_on_boundary (2 * τ) A p rfl hKG⟩

/-- At a strict slow critical point, both limiting Gram variables equal the limiting
lateral square, so the projected Gram hypothesis for reconstruction follows from `X,T`. -/
theorem IsSolution.projected_gram_limit_of_slow_coordinates {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) (V : Weight k r) {Xlimit : Weight r n} {Nlimit : Weight r r}
    (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hT : Tendsto (fun t => compress V (normalizedDefect τ (W t) (M t))) atTop (𝓝 (Nlimit * Nlimit))) :
    Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit)) := by
  let X := fun t => Vᵀ * W t
  let T := fun t => compress V (normalizedDefect τ (W t) (M t))
  let q := 2 * τ
  have hq : q ≠ 0 := by dsimp only [q]; positivity
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  have hs : Tendsto (fun _ : ℝ => 1 - q) atTop (𝓝 (1 - q)) := tendsto_const_nhds
  have hqInv : Tendsto (fun _ : ℝ => q⁻¹) atTop (𝓝 q⁻¹) := tendsto_const_nhds
  have hS := hqInv.smul ((tendsto_matrix_mul hX (tendsto_matrix_transpose hX)).sub (hs.smul hT))
  change Tendsto (fun t => q⁻¹ • (X t * (X t)ᵀ - (1 - q) • T t)) atTop
    (𝓝 (q⁻¹ • (Xlimit * Xlimitᵀ - (1 - q) • (Nlimit * Nlimit)))) at hS
  have he : Nlimit * Nlimit - (1 - q) • (Nlimit * Nlimit) = q • (Nlimit * Nlimit) := by module
  rw [hGram, he, smul_smul, inv_mul_cancel₀ hq, one_smul] at hS
  refine hS.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
  have hM := (h t ht).1
  have hCoord := compressedGramRoot_sq_in_coordinates hε V (W t) hM
  change q • (compressedGramRoot V (M t) * compressedGramRoot V (M t)) =
    X t * (X t)ᵀ - (1 - q) • T t at hCoord
  rw [← hCoord, smul_smul, inv_mul_cancel₀ hq, one_smul, (compressedGramRoot_spec V hM).2]

/-- At the endpoint, the exponentially decaying defect supplies the same Gram limit using only
the projected feedforward limit. -/
theorem IsSolution.projected_gram_limit_at_endpoint {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    (V : Weight k r) {Xlimit : Weight r n} {Nlimit : Weight r r}
    (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit)) :
    Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit)) := by
  let D := fun t => compress V (defect (1 / 2) (W t) (M t))
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    refine (tendsto_decay (show 0 < (1 / 4 : ℝ) by norm_num)).congr fun t => ?_
    congr 1
    ring
  have hD₀ : Tendsto (fun _ : ℝ => D 0) atTop (𝓝 (D 0)) := tendsto_const_nhds
  have hD : Tendsto D atTop (𝓝 0) := by
    have hp : Tendsto (fun t => Real.exp (-(4 * t)) • D 0) atTop (𝓝 0) := by
      simpa only [zero_smul] using hExp.smul hD₀
    refine hp.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    simp only [D, h.endpoint_defect_eq hA ht, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hx := (tendsto_matrix_mul hX (tendsto_matrix_transpose hX)).sub hD
  rw [hGram, sub_zero] at hx
  refine hx.congr' (Eventually.of_forall fun t => ?_)
  change (Vᵀ * W t) * (Vᵀ * W t)ᵀ - D t = compress V (M t * M t)
  simp only [D, compress, defect, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- In an empty kernel frame the whole trajectory collapses, without a compressed convergence
hypothesis. -/
theorem IsSolution.full_collapse_of_empty_kernel_frame {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (U : Weight k d) (V : Weight k 0) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hproj : U * Uᵀ + V * Vᵀ = 1) :
    Tendsto W atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 0) ∧
      Tendsto (fun t => filters (W t) (M t)) atTop (𝓝 0) ∧
      Tendsto (weightedFilters τ C W M) atTop (𝓝 0) := by
  have hV0 : V * Vᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_empty, Matrix.zero_apply]
  rw [hV0, add_zero] at hproj
  rw [hproj] at hU
  have hKpsd := hU.add (psd_scale (Matrix.PosSemidef.one : (1 : Weight k k).PosSemidef) hκ.le)
  rw [sub_add_cancel] at hKpsd
  have hp : Klimit.PosDef := by
    refine ⟨hKpsd.1, fun x hx => ?_⟩
    have hcomp := hU.2 x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hcomp
    have hxpos : 0 < dotProduct x x := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) ?_
      exact Ne.symm (mt dotProduct_self_eq_zero.mp hx)
    simpa only [star_trivial] using (mul_pos hκ hxpos).trans_le hcomp
  exact h.full_collapse_of_scaledInverse_limit_posDef hτ hhalf hA hC hCs hK hp

end HebbianPCA
