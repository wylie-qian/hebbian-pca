import HebbianPCA.FiniteLength
import HebbianPCA.GradientInequality
import HebbianPCA.SlowDynamics
import HebbianPCA.SquareRoot

/-! Tail bounds and energy estimates for the actual compressed trajectories. -/

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

private theorem normalized_defect_symm (τ : ℝ) (W : Weight k n) {M : Weight k k}
    (hM : M.IsSymm) : (normalizedDefect τ W M).IsSymm := by
  simp only [Matrix.IsSymm, normalizedDefect, defect, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq]

private theorem compress_isSymm {M : Weight k k} (hM : M.IsSymm) (V : Weight k r) :
    (compress V M).IsSymm := by
  simp only [compress, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-- The square of the lateral matrix retains a uniform floor when compressed to the
kernel frame of the limiting scaled inverse. -/
theorem IsSolution.eventually_compressed_square_floor {τ : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1 / 2) {A : Weight n n} (hA : A.PosDef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop,
      (compress V (M t * M t) - c ^ 2 • (1 : Weight r r)).PosSemidef := by
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hMs₀ : (M 0)ᵀ = M 0 := by simpa using (h 0 left_mem_Ici).1.isHermitian.eq
  have hDs : (defect τ (W 0) (M 0)).IsSymm := by
    simp only [Matrix.IsSymm, defect, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMs₀]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  let c := τ * a
  have hc : 0 < c := mul_pos hτ ha
  have hct : c < 2 * τ * a := by dsimp [c]; nlinarith only [mul_pos hτ ha]
  have hP := h.eventually_compress_kernel_lower hτ hhalf ha.le hdn hct hAs hAfloor hD hK V hV hKV
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hP] with t ht hPt
  let C := Vᵀ * M t * U
  have hMs : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
  have hGram : (C * Cᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose C
  rw [compressed_square_eq U V hproj hMs]
  have hp := (square_floor_of_floor hc hPt).add hGram
  have heq : compress V (M t) * compress V (M t) - c ^ 2 • (1 : Weight r r) + C * Cᵀ =
      compress V (M t) * compress V (M t) + C * Cᵀ - c ^ 2 • 1 := by abel
  exact heq ▸ hp

private theorem eventually_matrix_floor_of_forcing {T P : ℝ → Weight r r} {a : ℝ} (ha : 0 < a)
    (hSym : ∀ᶠ t in atTop, (T t).IsSymm)
    (hDer : ∀ᶠ t in atTop, ∀ i j, HasDerivAt (fun s => T s i j) (((4 : ℝ) • (P t - T t)) i j) t)
    (hFloor : ∀ᶠ t in atTop, (P t - a • (1 : Weight r r)).PosSemidef) :
    ∀ᶠ t in atTop, (T t - (a / 2) • (1 : Weight r r)).PosSemidef := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hSym.and (hDer.and hFloor))
  obtain ⟨b, hb, hbFloor⟩ := exists_posSemidef_add_smul_one_of_isSymm (hs s le_rfl).1
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-(4 * (t - s)))) atTop (𝓝 0) := by
    have hTime : Tendsto (fun t : ℝ => t - s) atTop atTop := by
      refine tendsto_atTop.2 fun c => ?_
      filter_upwards [eventually_ge_atTop (c + s)] with t ht
      linarith only [ht]
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp
      (hTime.const_mul_atTop_of_neg (show (-4 : ℝ) < 0 by norm_num))
  have hSmall : ∀ᶠ t in atTop, (a + b) * Real.exp (-(4 * (t - s))) < a / 2 := by
    have hl : Tendsto (fun t : ℝ => (a + b) * Real.exp (-(4 * (t - s)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDecay.const_mul (a + b)
    exact (tendsto_order.1 hl).2 (a / 2) (half_pos ha)
  filter_upwards [eventually_ge_atTop s, hSmall] with t hst hsmall
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((hs t hst).1.sub (Matrix.isSymm_one.smul (a / 2))).eq
  · intro v
    let normSq := dotProduct v v
    let q (x : ℝ) := dotProduct v (T x *ᵥ v)
    let p (x : ℝ) := dotProduct v (P x *ᵥ v)
    let F (x : ℝ) := Real.exp (4 * (x - s)) * (q x - a * normSq)
    let dF (x : ℝ) := 4 * Real.exp (4 * (x - s)) * (p x - a * normSq)
    have hd (x : ℝ) (hx : s ≤ x) : HasDerivAt F (dF x) x := by
      have hq : HasDerivAt q (4 * (p x - q x)) x := by
        have hv (i : Fin r) : HasDerivAt (fun y => (T y *ᵥ v) i)
            ((((4 : ℝ) • (P x - T x)) *ᵥ v) i) x := by
          simp only [Matrix.mulVec, dotProduct]
          exact HasDerivAt.sum (u := Finset.univ) fun j _ => ((hs x hx).2.1 i j).mul_const (v j)
        have hq' : HasDerivAt q (dotProduct v (((4 : ℝ) • (P x - T x)) *ᵥ v)) x :=
          HasDerivAt.sum (u := Finset.univ) fun i _ => (hv i).const_mul (v i)
        simpa only [Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
          smul_eq_mul, p, q] using hq'
      have he : HasDerivAt (fun y : ℝ => Real.exp (4 * (y - s))) (4 * Real.exp (4 * (x - s))) x := by
        simpa only [one_mul, mul_one, mul_comm] using (((hasDerivAt_id' x).sub_const s).const_mul 4).exp
      convert he.mul (hq.sub_const (a * normSq)) using 1
      dsimp only [dF]
      ring
    have hn (x : ℝ) (hx : s ≤ x) : 0 ≤ dF x := by
      have hq : 0 ≤ p x - a * normSq := by
        simpa only [p, normSq, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] using ((hs x hx).2.2).2 v
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hq
    have hmono : MonotoneOn F (Ici s) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv ▸ hn x (interior_subset hx))
    have hBase := hmono (left_mem_Ici : s ∈ Ici s) (mem_Ici.mpr hst) hst
    have hb' : 0 ≤ q s + b * normSq := by
      simpa only [q, normSq, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using hbFloor.2 v
    have hbase : -(a + b) * normSq ≤ F t := by
      apply le_trans _ hBase
      simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith only [hb']
    have hscaled := mul_le_mul_of_nonneg_left hbase (Real.exp_pos (-(4 * (t - s)))).le
    dsimp only [F] at hscaled
    rw [← mul_assoc (Real.exp _) (Real.exp _) _, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hscaled
    have hp : 0 ≤ normSq := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hsp := mul_le_mul_of_nonneg_right hsmall.le hp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change 0 ≤ q t - a / 2 * normSq
    nlinarith only [hscaled, hsp]

/-- Strict compressed trajectories eventually have simultaneous positive floors for the
normalized defect and the compressed lateral square. -/
theorem IsSolution.eventually_strict_slow_floors {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop,
      (compress V (normalizedDefect τ (W t) (M t)) - c • (1 : Weight r r)).PosSemidef ∧
      (compress V (M t * M t) - c • (1 : Weight r r)).PosSemidef := by
  obtain ⟨b, hb, hP⟩ := h.eventually_compressed_square_floor hτ hhalf.le hA hK U V hV hKV hproj
  let T := fun t => compress V (normalizedDefect τ (W t) (M t))
  let P := fun t => compress V (M t * M t)
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hε : 1 - 2 * τ ≠ 0 := by linarith only [hhalf]
  have hSym : ∀ᶠ t in atTop, (T t).IsSymm := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hMs : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
    exact compress_isSymm (normalized_defect_symm τ (W t) hMs) V
  have hDer : ∀ᶠ t in atTop, ∀ i j, HasDerivAt (fun s => T s i j) (((4 : ℝ) • (P t - T t)) i j) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j
    have hD := h.hasDerivWithinAt_projected_normalizedDefect hτ.ne' hε hAs V ht.le i j
    dsimp only at hD
    rw [(compressedGramRoot_spec V (h t ht.le).1).2] at hD
    exact hD.hasDerivAt (Ici_mem_nhds ht)
  have hT := eventually_matrix_floor_of_forcing (sq_pos_of_pos hb) hSym hDer hP
  refine ⟨b ^ 2 / 2, half_pos (sq_pos_of_pos hb), ?_⟩
  filter_upwards [hT, hP] with t hTt hPt
  refine ⟨hTt, ?_⟩
  have hRest : 0 ≤ b ^ 2 - b ^ 2 / 2 := sub_nonneg.mpr (div_le_self (sq_nonneg _) (by norm_num))
  have hSum := hPt.add (psd_scale Matrix.PosSemidef.one hRest)
  have he : P t - b ^ 2 • (1 : Weight r r) + (b ^ 2 - b ^ 2 / 2) • 1 = P t - (b ^ 2 / 2) • 1 := by
    module
  exact he ▸ hSum

/-- The square-root argument of the strict slow lateral matrix. -/
noncomputable def strictSquareArgument (τ : ℝ) (Y : Weight r n) (T : Weight r r) : Weight r r :=
  (2 * τ)⁻¹ • (Y * Yᵀ - (1 - 2 * τ) • T)

/-- The strict slow energy is a function of the compressed feedforward and defect coordinates. -/
noncomputable def strictSlowEnergy (τ : ℝ) (A : Weight n n) (p : State r n) : ℝ :=
  potential τ A p.1 (psdSquareRoot (strictSquareArgument τ p.1 p.2)) (psdSquareRoot p.2)

/-- The feedforward gradient expressed by the two square-root coordinates. -/
noncomputable def strictSlowGradY (A : Weight n n) (Y : Weight r n) (N : Weight r r) : Weight r n :=
  Y * A⁻¹ - N⁻¹ * Y

/-- The normalized defect gradient expressed by the two inverse square roots. -/
noncomputable def strictSlowGradT (τ : ℝ) (N S : Weight r r) : Weight r r :=
  ((1 - 2 * τ) / 2) • (N⁻¹ - S⁻¹)

private theorem hasDerivWithinAt_trace_entries {R : ℝ → Weight r r} {J : Weight r r}
    {s : Set ℝ} {t : ℝ} (hR : ∀ i j, HasDerivWithinAt (fun u => R u i j) (J i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (R u)) (Matrix.trace J) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hR i i

private theorem trace_swap_feedforward {B : Weight n n} (hB : B.IsSymm) (Y Z : Weight r n) :
    Matrix.trace (Z * B * Yᵀ) = Matrix.trace (Y * B * Zᵀ) := by
  rw [← Matrix.trace_transpose (Z * B * Yᵀ)]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq, Matrix.mul_assoc]

private theorem trace_swap_lateral {B : Weight r r} (hB : B.IsSymm) (Y Z : Weight r n) :
    Matrix.trace (B * (Z * Yᵀ)) = Matrix.trace (B * (Y * Zᵀ)) := by
  rw [← Matrix.trace_transpose (B * (Z * Yᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB.eq, Matrix.trace_mul_comm (Y * Zᵀ) B]

/-- The strict compressed energy has the stated directional gradient formula along every
relative differentiable trajectory with positive definite square-root arguments. -/
theorem hasDerivWithinAt_strictSlowEnergy {τ : ℝ} (hτ : τ ≠ 0) {A : Weight n n} (hA : A.PosDef)
    {Y : ℝ → Weight r n} {T : ℝ → Weight r r} {s : Set ℝ} {t : ℝ} {JY : Weight r n}
    {JT : Weight r r} (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (JY i j) s t)
    (hT : ∀ i j, HasDerivWithinAt (fun u => T u i j) (JT i j) s t)
    (hP : (strictSquareArgument τ (Y t) (T t)).PosDef) (hT₀ : (T t).PosDef)
    (hNearP : ∀ᶠ u in 𝓝[s] t, (strictSquareArgument τ (Y u) (T u)).PosSemidef)
    (hNearT : ∀ᶠ u in 𝓝[s] t, (T u).PosSemidef) :
    let N := psdSquareRoot (strictSquareArgument τ (Y t) (T t))
    let S := psdSquareRoot (T t)
    HasDerivWithinAt (fun u => strictSlowEnergy τ A (Y u, T u))
      (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT)) s t := by
  let ε := 1 - 2 * τ
  let q := 2 * τ
  let P := fun u => strictSquareArgument τ (Y u) (T u)
  let N := psdSquareRoot (P t)
  let S := psdSquareRoot (T t)
  let JP := q⁻¹ • (JY * (Y t)ᵀ + Y t * JYᵀ - ε • JT)
  have hq : q ≠ 0 := mul_ne_zero (by norm_num) hτ
  have hN := psdSquareRoot_posDef hP
  have hNs : N⁻¹.IsSymm := by simpa using hN.inv.isHermitian.eq
  have hAs : A⁻¹.IsSymm := by simpa using hA.inv.isHermitian.eq
  have hYT (i : Fin n) (j : Fin r) : HasDerivWithinAt (fun u => (Y u)ᵀ i j) (JYᵀ i j) s t := hY j i
  have hGram := hasDerivWithinAt_matrix_mul_apply hY hYT
  have hPd (i j : Fin r) : HasDerivWithinAt (fun u => P u i j) (JP i j) s t := by
    simpa only [P, strictSquareArgument, JP, q, ε, Matrix.sub_apply, Matrix.smul_apply] using
      ((hGram i j).sub ((hT i j).const_smul ε)).const_smul q⁻¹
  have hNd := hasDerivWithinAt_trace_psdSquareRoot hP hNearP hPd
  have hSd := hasDerivWithinAt_trace_psdSquareRoot hT₀ hNearT hT
  have hYA (i : Fin r) (j : Fin n) : HasDerivWithinAt (fun u => (Y u * A⁻¹) i j) ((JY * A⁻¹) i j) s t := by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply (Y' := (0 : Weight n n)) hY
      (fun a b => hasDerivWithinAt_const t s (A⁻¹ a b)) i j
  have hKd := hasDerivWithinAt_trace_entries (hasDerivWithinAt_matrix_mul_apply hYA hYT)
  have hd := (((hKd.const_mul (1 / 2 : ℝ)).sub (hNd.const_mul q)).sub (hSd.const_mul ε))
  have hAlg :
      (1 / 2 : ℝ) * Matrix.trace (JY * A⁻¹ * (Y t)ᵀ + Y t * A⁻¹ * JYᵀ) -
        q * ((1 / 2 : ℝ) * Matrix.trace (N⁻¹ * JP)) - ε * ((1 / 2 : ℝ) * Matrix.trace (S⁻¹ * JT)) =
      Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT) := by
    have hqFactor : q * ((1 / 2 : ℝ) * q⁻¹) = 1 / 2 := by
      field_simp [hq]
      ring
    simp only [strictSlowGradY, strictSlowGradT, JP, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, smul_eq_mul, trace_swap_feedforward hAs (Y t) JY, trace_swap_lateral hNs (Y t) JY]
    rw [← mul_assoc q (1 / 2 : ℝ), mul_assoc q (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ) q⁻¹,
      ← mul_assoc q ((1 / 2 : ℝ) * q⁻¹), hqFactor, ← Matrix.mul_assoc]
    dsimp only [ε]
    ring
  dsimp only
  change HasDerivWithinAt (fun u => strictSlowEnergy τ A (Y u, T u))
    (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT)) s t
  rw [← hAlg]
  exact hd

/-- The residual driving the slow flow, measured by the feedforward gradient and the
gap between the two roots. It vanishes exactly at a stationary point on the positive domain. -/
noncomputable def strictSlowResidual (τ : ℝ) (A : Weight n n) (p : State r n) : ℝ :=
  let N := psdSquareRoot (strictSquareArgument τ p.1 p.2)
  let S := psdSquareRoot p.2
  Real.sqrt ((∑ i, ∑ j, (strictSlowGradY A p.1 N) i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2))

/-- The exact energy rate of the perturbed slow equations. -/
noncomputable def strictSlowEnergyRate (τ : ℝ) (A : Weight n n) (Y E : Weight r n)
    (N S : Weight r r) : ℝ :=
  let G := strictSlowGradY A Y N
  (-2 : ℝ) * Matrix.trace (G * A * Gᵀ) + Matrix.trace (G * Eᵀ) +
    (2 * (1 - 2 * τ)) * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S))

theorem idealSlowFeedforward_eq_neg_gradient {A : Weight n n} (hA : A.PosDef)
    (Y : Weight r n) (N : Weight r r) :
    idealSlowFeedforward A Y N = (-2 : ℝ) • (strictSlowGradY A Y N * A) := by
  simp only [idealSlowFeedforward, strictSlowGradY, Matrix.sub_mul,
    Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit]
  module

private theorem strictSlow_energy_gradient_rate {τ : ℝ} {A : Weight n n} (hA : A.PosDef)
    (Y E : Weight r n) (N S : Weight r r) :
    Matrix.trace (strictSlowGradY A Y N * (idealSlowFeedforward A Y N + E)ᵀ) +
      Matrix.trace (strictSlowGradT τ N S * ((4 : ℝ) • (N * N - S * S))) =
      strictSlowEnergyRate τ A Y E N S := by
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  rw [idealSlowFeedforward_eq_neg_gradient hA]
  simp only [strictSlowGradT, strictSlowEnergyRate, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, hAs, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, smul_smul, Matrix.mul_assoc]
  ring

private theorem trace_psd_nonneg {B : Weight r r} (hB : B.PosSemidef) : 0 ≤ Matrix.trace B := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hB.2 (Pi.single i 1)

private theorem trace_mul_transpose_eq_sum {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (X * Yᵀ) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private theorem trace_weighted_lower {a b : ℕ} {B : Weight b b} (X : Weight a b) {c : ℝ}
    (h : (B - c • (1 : Weight b b)).PosSemidef) :
    c * (∑ i, ∑ j, X i j ^ 2) ≤ Matrix.trace (X * B * Xᵀ) := by
  have hN := trace_psd_nonneg (h.mul_mul_conjTranspose_same X)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, trace_mul_transpose_eq_sum, ← pow_two] using hN

/-- Inverting a positive definite matrix changes an upper scalar cap to a lower scalar floor. -/
theorem inverse_floor_of_cap {M : Weight r r} (hM : M.PosDef) {b : ℝ} (hb : 0 < b)
    (hcap : (b • (1 : Weight r r) - M).PosSemidef) :
    (M⁻¹ - b⁻¹ • (1 : Weight r r)).PosSemidef := by
  let R := psdSquareRoot M
  have hR := psdSquareRoot_posSemidef M
  have hR2 : R * R = M := psdSquareRoot_sq hM.posSemidef
  have hC := hcap.mul_mul_conjTranspose_same R
  rw [hR.isHermitian.eq] at hC
  have hProd : R * M * R = M * M := by
    nth_rw 1 [← hR2]
    calc
      _ = (R * R) * (R * R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR2]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hR2, hProd] at hC
  have hI := hC.conjTranspose_mul_mul_same M⁻¹
  have hd := hM.det_pos.ne'.isUnit
  have hEq : M⁻¹ * (M * M) * M⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_mul_cancel_left M M hd, Matrix.mul_nonsing_inv M hd]
  rw [hM.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul M hd, Matrix.one_mul, hEq] at hI
  have hScaled := psd_scale hI (inv_nonneg.mpr hb.le)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hScaled

private theorem scalar_cross_le {a x y : ℝ} (ha : 0 < a) :
    x * y ≤ a * x ^ 2 + y ^ 2 / (4 * a) := by
  have hp : 0 ≤ (2 * a * x - y) ^ 2 := sq_nonneg _
  have ha4 : 0 < 4 * a := by positivity
  have hh : x * y - a * x ^ 2 ≤ y ^ 2 / (4 * a) := by
    apply (le_div_iff₀ ha4).2
    nlinarith only [hp]
  linarith only [hh]

/-- The energy rate controls both residuals with an error proportional to the square of
the entrywise perturbation bound. -/
theorem strictSlowEnergyRate_le {τ : ℝ} (hε : 0 < 1 - 2 * τ)
    {A : Weight n n} {a b : ℝ} (ha : 0 < a)
    (hAfloor : (A - a • (1 : Weight n n)).PosSemidef)
    (Y E : Weight r n) {N S : Weight r r} (hN : N.PosDef) (hS : S.PosDef)
    (hNfloor : (N⁻¹ - b • (1 : Weight r r)).PosSemidef) {e : ℝ}
    (hError : ∀ i j, |E i j| ≤ e) :
    strictSlowEnergyRate τ A Y E N S ≤
      -min a (2 * (1 - 2 * τ) * b) *
        ((∑ i, ∑ j, (strictSlowGradY A Y N) i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2)) +
      ((r : ℝ) * n / (4 * a)) * e ^ 2 := by
  let G := strictSlowGradY A Y N
  let D := N - S
  let gY := ∑ i, ∑ j, G i j ^ 2
  let gD := ∑ i, ∑ j, D i j ^ 2
  let c := 2 * (1 - 2 * τ)
  have hgY : 0 ≤ gY := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgD : 0 ≤ gD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ c := mul_nonneg (by norm_num) hε.le
  have hA := trace_weighted_lower G hAfloor
  have hDt : Dᵀ = D := by
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    have hSs : Sᵀ = S := by simpa using hS.isHermitian.eq
    simp only [D, Matrix.transpose_sub, hNs, hSs]
  have hRoot := trace_inv_sub_mul_sq_sub hN hS
  change _ = -Matrix.trace (Dᵀ * N⁻¹ * D) - Matrix.trace (Dᵀ * S⁻¹ * D) at hRoot
  rw [hDt] at hRoot
  have hn : b * gD ≤ Matrix.trace (D * N⁻¹ * D) := by
    simpa only [hDt] using trace_weighted_lower D hNfloor
  have hs : 0 ≤ Matrix.trace (D * S⁻¹ * D) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hDt] using
      trace_psd_nonneg (hS.inv.posSemidef.mul_mul_conjTranspose_same D)
  have hNorm : c * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S)) ≤ -(c * b) * gD := by
    rw [hRoot]
    have hl : -Matrix.trace (D * N⁻¹ * D) - Matrix.trace (D * S⁻¹ * D) ≤ -(b * gD) := by
      linarith only [hn, hs]
    exact (mul_le_mul_of_nonneg_left hl hc).trans_eq (by ring)
  have hCross : Matrix.trace (G * Eᵀ) ≤ a * gY + ((r : ℝ) * n / (4 * a)) * e ^ 2 := by
    rw [trace_mul_transpose_eq_sum]
    calc
      _ ≤ ∑ i, ∑ j, (a * G i j ^ 2 + e ^ 2 / (4 * a)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hE : E i j ^ 2 ≤ e ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hError i j) 2
        exact (scalar_cross_le ha).trans
          (add_le_add_left (div_le_div_of_nonneg_right hE (by positivity : 0 ≤ 4 * a)) _)
      _ = _ := by
        simp only [gY, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  change -2 * Matrix.trace (G * A * Gᵀ) + Matrix.trace (G * Eᵀ) +
    c * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S)) ≤
      -min a (c * b) * (gY + gD) + _
  have hAd : -2 * Matrix.trace (G * A * Gᵀ) ≤ -2 * (a * gY) :=
    mul_le_mul_of_nonpos_left hA (by norm_num)
  have hminY := mul_le_mul_of_nonneg_right (min_le_left a (c * b)) hgY
  have hminD := mul_le_mul_of_nonneg_right (min_le_right a (c * b)) hgD
  nlinarith only [hCross, hNorm, hAd, hminY, hminD]

theorem posDef_of_positive_floor {P : Weight r r} {c : ℝ} (hc : 0 < c)
    (hFloor : (P - c • (1 : Weight r r)).PosSemidef) : P.PosDef := by
  have h := hFloor.isHermitian.eq
  have hSym : (P - c • (1 : Weight r r)).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSymP : P.IsSymm := by
    simpa only [sub_add_cancel] using hSym.add (Matrix.isSymm_one.smul c)
  refine ⟨(by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSymP.eq), ?_⟩
  intro v hv
  have hv₂ : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight r r).PosDef).2 v hv
  have hlow := hFloor.2 v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hlow
  exact (mul_pos hc hv₂).trans_le hlow

theorem strictSquareArgument_eq_compressed_square {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    strictSquareArgument τ (Vᵀ * W) (compress V (normalizedDefect τ W M)) = compress V (M * M) := by
  have hsq := compressedGramRoot_sq_in_coordinates hε V W hM
  dsimp only at hsq
  rw [strictSquareArgument, ← hsq, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hτ),
    one_smul, (compressedGramRoot_spec V hM).2]

/-- The actual strict compressed trajectory has the stated differentiable rate and
exponentially small error on a tail of the original time axis. -/
theorem IsSolution.eventually_strict_slow_energy_rate {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let Y := fun s => Vᵀ * W s
      let T := fun s => compress V (normalizedDefect τ (W s) (M s))
      let N := psdSquareRoot (strictSquareArgument τ (Y t) (T t))
      let S := psdSquareRoot (T t)
      let E := slowFeedforwardError A (Y t) (Vᵀ * filters (W t) (M t)) N
      let JY := idealSlowFeedforward A (Y t) N + E
      let JT := (4 : ℝ) • (N * N - S * S)
      N.PosDef ∧ S.PosDef ∧
        (∀ i j, HasDerivAt (fun u => Y u i j) (JY i j) t) ∧
        (∀ i j, HasDerivAt (fun u => T u i j) (JT i j) t) ∧
        HasDerivAt (fun u => strictSlowEnergy τ A (Y u, T u)) (strictSlowEnergyRate τ A (Y t) E N S) t ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) := by
  obtain ⟨B, hB, hDyn⟩ := h.eventually_slowDynamics hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  obtain ⟨c, hc, hFloors⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨t₀, hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hFloors)
  have hε : 1 - 2 * τ ≠ 0 := by linarith only [hhalf]
  refine ⟨B, hB, ?_⟩
  filter_upwards [hDyn, eventually_gt_atTop (max t₀ 0)] with t htDyn ht
  let Y := fun s => Vᵀ * W s
  let T := fun s => compress V (normalizedDefect τ (W s) (M s))
  let P := fun s => strictSquareArgument τ (Y s) (T s)
  let N := psdSquareRoot (P t)
  let S := psdSquareRoot (T t)
  let E := slowFeedforwardError A (Y t) (Vᵀ * filters (W t) (M t)) N
  let JY := idealSlowFeedforward A (Y t) N + E
  let JT := (4 : ℝ) • (N * N - S * S)
  have ht₀ : t₀ < t := (le_max_left _ _).trans_lt ht
  have htpos : 0 < t := (le_max_right _ _).trans_lt ht
  have huPD (u : ℝ) (hu : t₀ ≤ u) : (P u).PosDef ∧ (T u).PosDef := by
    obtain ⟨hu₀, hT, hP⟩ := hs u hu
    have hEq : P u = compress V (M u * M u) :=
      strictSquareArgument_eq_compressed_square hτ.ne' hε V (W u) (h u hu₀).1
    rw [hEq]
    exact ⟨posDef_of_positive_floor hc hP, posDef_of_positive_floor hc hT⟩
  have hAt := huPD t ht₀.le
  have hN : N.PosDef := psdSquareRoot_posDef hAt.1
  have hS : S.PosDef := psdSquareRoot_posDef hAt.2
  have hNear : ∀ᶠ u in 𝓝[Ici 0] t, (P u).PosDef ∧ (T u).PosDef := by
    have he : ∀ᶠ u in 𝓝[Ici 0] t, t₀ ≤ u := nhdsWithin_le_nhds (Ici_mem_nhds ht₀)
    exact he.mono huPD
  change N.PosDef ∧
      (∀ i j, HasDerivWithinAt (fun u => Y u i j) (JY i j) (Ici 0) t) ∧
      (∀ i j, HasDerivWithinAt (fun u => T u i j) (((4 : ℝ) • (N * N - T t)) i j) (Ici 0) t) ∧
      (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) at htDyn
  obtain ⟨_, hY', hT', hErr⟩ := htDyn
  have hSsq : S * S = T t := psdSquareRoot_sq hAt.2.posSemidef
  have hT'' (i j : Fin r) : HasDerivWithinAt (fun u => T u i j) (JT i j) (Ici 0) t := by
    simpa only [JT, hSsq] using hT' i j
  have hD := hasDerivWithinAt_strictSlowEnergy hτ.ne' hA hY' hT'' hAt.1 hAt.2
    (hNear.mono fun _ hu => hu.1.posSemidef) (hNear.mono fun _ hu => hu.2.posSemidef)
  change HasDerivWithinAt _ (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) +
    Matrix.trace (strictSlowGradT τ N S * JT)) _ _ at hD
  have hRate := strictSlow_energy_gradient_rate hA (Y t) E N S (τ := τ)
  change Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) +
    Matrix.trace (strictSlowGradT τ N S * JT) = strictSlowEnergyRate τ A (Y t) E N S at hRate
  rw [hRate] at hD
  change N.PosDef ∧ S.PosDef ∧ _
  exact ⟨hN, hS, fun i j => (hY' i j).hasDerivAt (Ici_mem_nhds htpos),
    fun i j => (hT'' i j).hasDerivAt (Ici_mem_nhds htpos), hD.hasDerivAt (Ici_mem_nhds htpos), hErr⟩

end HebbianPCA
