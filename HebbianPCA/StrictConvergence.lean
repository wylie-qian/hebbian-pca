import HebbianPCA.CompactEnergy
import HebbianPCA.StrictLocalGap

/-! Finite length and point convergence for strict compressed slow trajectories. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private theorem strict_slow_energy_continuousOn {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (A : Weight n n) {K : Set (State r n)} (hD : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (strictSlowEnergy τ A) K := by
  obtain ⟨hN, hS, _, _, _, _, _⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  have hKinetic : Continuous (fun p : State r n => Matrix.trace (p.1 * A⁻¹ * p.1ᵀ)) :=
    ((continuous_fst.matrix_mul continuous_const).matrix_mul
      continuous_fst.matrix_transpose).matrix_trace
  have hTrace : Continuous (Matrix.trace : Weight r r → ℝ) := continuous_id.matrix_trace
  change ContinuousOn (fun p : State r n => (1 / 2 : ℝ) * Matrix.trace (p.1 * A⁻¹ * p.1ᵀ) -
      (2 * τ) * Matrix.trace (idealSlowLateral τ p.1 p.2) - (1 - 2 * τ) * Matrix.trace (slowDefectRoot p)) K
  exact ((continuousOn_const.mul hKinetic.continuousOn).sub
    (continuousOn_const.mul (hTrace.comp_continuousOn hN))).sub
      (continuousOn_const.mul (hTrace.comp_continuousOn hS))

private theorem strict_slow_residual_continuousOn {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (A : Weight n n) {K : Set (State r n)} (hD : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (strictSlowResidual τ A) K := by
  obtain ⟨hN, hS, _, hNi, _, _, _⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  have hMul : Continuous (fun p : Weight r r × Weight r n => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hA : Continuous (fun p : State r n => p.1 * A⁻¹) := continuous_fst.matrix_mul continuous_const
  have hGrad : ContinuousOn (fun p => strictSlowGradY A p.1 (idealSlowLateral τ p.1 p.2)) K :=
    hA.continuousOn.sub (hMul.comp_continuousOn' (hNi.prodMk continuous_fst.continuousOn))
  exact Real.continuous_sqrt.comp_continuousOn
    (((continuous_frobenius_sq r n).comp_continuousOn hGrad).add
      ((continuous_frobenius_sq r r).comp_continuousOn (hN.sub hS)))

private theorem strict_slow_residual_nonneg (τ : ℝ) (A : Weight n n) (p : State r n) :
    0 ≤ strictSlowResidual τ A p := Real.sqrt_nonneg _

private theorem entry_norm_le_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ}
    (hB : (∑ i, ∑ j, X i j ^ 2) ≤ B) (i : Fin a) (j : Fin b) :
    ‖X i j‖ ≤ Real.sqrt B := by
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((entry_sq_le_frobenius_sq X i j).trans hB)

/-- The actual strict compressed trajectory has finite length on a tail and converges
to a single state with vanishing slow residual. -/
theorem IsSolution.strict_projected_finite_length {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    let X := fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
    (∃ T : ℝ, MeasureTheory.IntegrableOn (fun t => ‖deriv X t‖) (Ioi T)) ∧
      (∃ p : State r n, Tendsto X atTop (𝓝 p)) ∧
      Tendsto (fun t => strictSlowResidual τ A (X t)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hAlo⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  obtain ⟨aMax, haMax, hAhi⟩ := fixed_matrix_entry_abs_bound A
  obtain ⟨c, b, K, hc, hb, hKc, hD, hBounds, hKtail⟩ :=
    h.exists_strict_slow_compact hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨B, hB, hRate⟩ := h.eventually_strict_slow_energy_rate hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  let X (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  let H := strictSlowEnergy (r := r) τ A
  let g := strictSlowResidual (r := r) τ A
  let N (t : ℝ) := idealSlowLateral τ (X t).1 (X t).2
  let S (t : ℝ) := slowDefectRoot (X t)
  let E (t : ℝ) := slowFeedforwardError A (X t).1 (Vᵀ * filters (W t) (M t)) (N t)
  let J (t : ℝ) : State r n :=
    (idealSlowFeedforward A (X t).1 (N t) + E t, (4 : ℝ) • (N t * N t - S t * S t))
  let dH (t : ℝ) := strictSlowEnergyRate τ A (X t).1 (E t) (N t) (S t)
  let β : ℝ := (2 * τ)⁻¹
  let ρ := min a (2 * (1 - 2 * τ) * (b + 1)⁻¹)
  let C : ℝ := ((r : ℝ) * n / (4 * a)) * B ^ 2
  let L₀ := max (2 * (n : ℝ) * aMax) (4 * (r : ℝ) * (Real.sqrt b + Real.sqrt b))
  let L := L₀ + B
  have hε : 0 < 1 - 2 * τ := by linarith only [hhalf]
  have hβ : 0 < β := by dsimp [β]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL₀ : 0 ≤ L₀ := (by positivity : 0 ≤ 2 * (n : ℝ) * aMax).trans (le_max_left _ _)
  have hL : 0 ≤ L := add_nonneg hL₀ hB
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hKtail.and hRate)
  have hXK (t : ℝ) (ht : t ∈ Ici t₀) : X t ∈ K := (ht₀ t ht).1
  have hJ (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt X (J t) t := by
    obtain ⟨_, _, hY, hT, _, _⟩ := (ht₀ t ht).2
    exact (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hY i j).prodMk
      (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hT i j)
  have hHd (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt (H ∘ X) (dH t) t := (ht₀ t ht).2.2.2.2.2.1
  have hErr (t : ℝ) (ht : t ∈ Ici t₀) (i : Fin r) (j : Fin n) :
      |E t i j| ≤ B * Real.exp (-β * t) := by
    have hE := (ht₀ t ht).2.2.2.2.2.2 i j
    change |E t i j| ≤ B * Real.exp (-(t / (2 * τ))) at hE
    have he : -(t / (2 * τ)) = -β * t := by simp only [β, div_eq_mul_inv]; ring
    rwa [he] at hE
  have hDiss (t : ℝ) (ht : t ∈ Ici t₀) : dH t ≤ -(ρ * (g (X t)) ^ 2) + C * Real.exp (-(2 * β) * t) := by
    have hN : (N t).PosDef := (ht₀ t ht).2.1
    have hS : (S t).PosDef := (ht₀ t ht).2.2.1
    have hTop := lateral_cap_of_frobenius_bound hN (hBounds _ (hXK t ht)).lateral
    have hInv := inverse_floor_of_cap hN (by positivity : 0 < b + 1) hTop
    have hEst := strictSlowEnergyRate_le hε ha hAlo (X t).1 (E t) hN hS hInv (hErr t ht)
    change dH t ≤ -ρ * _ + _ at hEst
    rw [strictSlowResidual_sq]
    have hExp : (Real.exp (-β * t)) ^ 2 = Real.exp (-(2 * β) * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, hExp, ← mul_assoc, neg_mul] at hEst
    exact hEst
  have hSpeed (t : ℝ) (ht : t ∈ Ici t₀) : ‖J t‖ ≤ L * (g (X t) + Real.exp (-β * t)) := by
    obtain hCap := hBounds _ (hXK t ht)
    have hNcap : ∀ i j, ‖N t i j‖ ≤ Real.sqrt b :=
      entry_norm_le_of_frobenius_sq (N t) hCap.lateral
    have hScap : ∀ i j, ‖S t i j‖ ≤ Real.sqrt b :=
      entry_norm_le_of_frobenius_sq (S t) hCap.defectRoot
    have hNorm := strictSlowVelocity_norm_le (strictSlowGradY A (X t).1 (N t)) (E t) A (N t) (S t)
      haMax (mul_nonneg hB (Real.exp_nonneg _))
      (fun i j => by simpa only [Real.norm_eq_abs] using hAhi i j) hNcap hScap
      (fun i j => by simpa only [Real.norm_eq_abs] using hErr t ht i j)
    have hJnorm : ‖J t‖ ≤ L₀ * g (X t) + B * Real.exp (-β * t) := by
      dsimp only [J]
      rw [idealSlowFeedforward_eq_neg_gradient hA]
      exact hNorm
    refine hJnorm.trans ?_
    calc
      _ ≤ L * g (X t) + L * Real.exp (-β * t) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
          (strict_slow_residual_nonneg τ A (X t)))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL₀) (Real.exp_nonneg _))
      _ = _ := by rw [mul_add]
  have hcH : ContinuousOn H K := strict_slow_energy_continuousOn hτ hc A hD
  have hcg : ContinuousOn g K := strict_slow_residual_continuousOn hτ hc A hD
  obtain ⟨pMax, _, hMax⟩ := hKc.exists_isMaxOn ⟨_, hXK t₀ left_mem_Ici⟩ hcg
  let speed := L * (g pMax + Real.exp (-β * t₀))
  have hspeed : 0 ≤ speed := mul_nonneg hL
    (add_nonneg (strict_slow_residual_nonneg τ A pMax) (Real.exp_nonneg _))
  have hLip : LipschitzOnWith ⟨speed, hspeed⟩ X (Ici t₀) := by
    apply (convex_Ici t₀).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hJ t ht).hasDerivWithinAt)
    intro t ht
    change ‖J t‖ ≤ speed
    exact (hSpeed t ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hMax (hXK t ht))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hβ.le)))) hL)
  have hUC : UniformContinuousOn (g ∘ X) (Ici t₀) := by
    rw [Metric.uniformContinuousOn_iff_le]
    intro ε hε
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKc.uniformContinuousOn_of_continuous hcg) ε hε
    obtain ⟨η, hη, hηX⟩ := Metric.uniformContinuousOn_iff_le.mp hLip.uniformContinuousOn δ hδ
    exact ⟨η, hη, fun t ht u hu htu => hδg _ (hXK t ht) _ (hXK u hu) (hηX t ht u hu htu)⟩
  obtain ⟨⟨t₁, hLen⟩, hLim, hZero⟩ := finiteLength_of_compact_gradient hKc
    (x := X) (z := X) (dx := J) (H := H) (g := g) (b := β) hρ hβ hC hL hXK hcH hcg hUC
    (fun t _ => strict_slow_residual_nonneg τ A (X t)) hJ hHd hDiss hSpeed
    (strictSlow_energy_gap_along_tail hτ hhalf hc hb hA hD hBounds hKtail)
  refine ⟨⟨max t₀ t₁, ?_⟩, hLim, hZero⟩
  apply (hLen.mono_set (Ioi_subset_Ioi (le_max_right t₀ t₁))).congr_fun _ measurableSet_Ioi
  intro t ht
  change ‖J t‖ = ‖deriv X t‖
  rw [(hJ t ((le_max_left t₀ t₁).trans (le_of_lt ht))).deriv]

/-- A fixed frame of the limiting kernel gives a single strict slow limit. -/
theorem IsSolution.strict_projected_converges {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ p : State r n,
      Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 p) ∧
      Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))))
        atTop (𝓝 0) := by
  obtain ⟨_, ⟨p, hLim⟩, hZero⟩ :=
    h.strict_projected_finite_length hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  exact ⟨p, hLim, hZero⟩

end HebbianPCA
