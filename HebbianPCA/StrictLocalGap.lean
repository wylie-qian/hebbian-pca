import HebbianPCA.DissipationBounds
import HebbianPCA.StrictLimit

/-! The local energy-gap inequality on the strict slow state domain. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {n r : ℕ}

theorem strictSlowResidual_sq (τ : ℝ) (A : Weight n n) (p : State r n) :
    let N := idealSlowLateral τ p.1 p.2
    let S := slowDefectRoot p
    (strictSlowResidual τ A p) ^ 2 =
      (∑ i, ∑ j, (strictSlowGradY A p.1 N) i j ^ 2) + ∑ i, ∑ j, (N - S) i j ^ 2 := by
  dsimp only
  simp only [strictSlowResidual, idealSlowLateral_eq_psdSquareRoot, slowLateralSquare,
    strictSquareArgument, slowDefectRoot]
  exact Real.sq_sqrt (by positivity)

private theorem strictSlowResidual_zero_reference {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {A : Weight n n} (hA : A.PosDef) {p : State r n} (hp : p ∈ strictSlowDomain τ c)
    (hzero : strictSlowResidual τ A p = 0) :
    let Q := slowPolarFrame p
    Q * Qᵀ = 1 ∧ Q * A * (1 - Qᵀ * Q) = 0 ∧
      strictSlowEnergy τ A p = -(1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q)) := by
  let N := idealSlowLateral τ p.1 p.2
  let S := slowDefectRoot p
  let R := slowPolarRoot p
  let Q := slowPolarFrame p
  obtain ⟨hN, hYA, hGram, hT⟩ := strictSlowLimit_critical hτ hA
    (posDef_of_positive_matrix_floor hc hp.2.1) (posDef_of_positive_matrix_floor hc hp.1) hzero
  rw [← idealSlowLateral_eq_psdSquareRoot] at hN hYA hGram hT
  change N.PosDef at hN
  change p.1 * A = N * p.1 at hYA
  change p.1 * p.1ᵀ = N * N at hGram
  change p.2 = N * N at hT
  obtain ⟨_, _, hR, _, _, _, _, _, _, _, hQ, hYQ⟩ := strictSlowDomain_root_data hτ hc hp
  have hRN : R = N := by
    have hP := (posDef_of_positive_matrix_floor hc hp.2.2).posSemidef
    have hh := hN.posSemidef.eq_sqrt_of_sq_eq hP (by simpa only [pow_two] using hGram.symm)
    change psdSquareRoot (p.1 * p.1ᵀ) = N
    rw [psdSquareRoot, dif_pos hP, ← hh]
  have hSN : S = N := by
    have hP := (posDef_of_positive_matrix_floor hc hp.1).posSemidef
    have hh := hN.posSemidef.eq_sqrt_of_sq_eq hP (by simpa only [pow_two] using hT.symm)
    change psdSquareRoot p.2 = N
    rw [psdSquareRoot, dif_pos hP, ← hh]
  have hQeq : Q = N⁻¹ * p.1 := by change R⁻¹ * p.1 = _; rw [hRN]
  have hQA : Q * A = p.1 := by
    rw [hQeq, Matrix.mul_assoc, hYA, Matrix.nonsing_inv_mul_cancel_left N _ hN.det_pos.ne'.isUnit]
  have hYinv : p.1 * A⁻¹ = Q := by
    rw [← hQA, Matrix.mul_nonsing_inv_cancel_right A Q hA.det_pos.ne'.isUnit]
  have hSupport : p.1 * (Qᵀ * Q) = p.1 := by
    rw [← Matrix.mul_assoc, hYQ]
    change R * (R⁻¹ * p.1) = p.1
    rw [Matrix.mul_nonsing_inv_cancel_left R _ hR.det_pos.ne'.isUnit]
  have hZ : Q * A * (1 - Qᵀ * Q) = 0 := by rw [hQA, Matrix.mul_sub, Matrix.mul_one, hSupport, sub_self]
  refine ⟨hQ, hZ, ?_⟩
  have hTraceK : Matrix.trace (p.1 * A⁻¹ * p.1ᵀ) = Matrix.trace R := by
    rw [hYinv, ← Matrix.trace_transpose (Q * p.1ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, hYQ]
  have hTraceP : Matrix.trace (A * (Qᵀ * Q)) = Matrix.trace R := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle A Qᵀ Q, hQA, hYQ]
  change potential τ A p.1 N S = -(1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q))
  rw [hSN, ← hRN, hTraceP]
  unfold potential
  rw [hTraceK]
  ring

/-- In the compact strict domain, every zero residual has a neighborhood with the
quadratic energy-gap estimate needed for the finite-length argument. -/
theorem strictSlow_local_energy_gap {τ c b : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hc : 0 < c)
    (hb : 0 ≤ b) {A : Weight n n} (hA : A.PosDef) {K : Set (State r n)}
    (hD : K ⊆ strictSlowDomain τ c) (hB : ∀ p ∈ K, SlowFrobeniusBounds τ b p)
    {p : State r n} (hp : p ∈ K) (hzero : strictSlowResidual τ A p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[K] p,
      |strictSlowEnergy τ A x - strictSlowEnergy τ A p| ≤ C * (strictSlowResidual τ A x) ^ 2 := by
  obtain ⟨hQ₀, hZ₀, hE₀⟩ := strictSlowResidual_zero_reference hτ hc hA (hD hp) hzero
  obtain ⟨C, hC, hNear⟩ := eventually_strict_energy_gap_le_residual hA hQ₀ hZ₀
    (show 0 ≤ 2 * τ by positivity) (show 0 < 1 - 2 * τ by linarith) (Real.sqrt_pos.mpr hc) hb
  have hQ : ContinuousOn slowPolarFrame K := (continuousOn_strictSlow_root_functions hτ hc hD).2.2.2.2.2.2
  have hP := (hQ p hp).eventually hNear
  let a := ((1 - 2 * τ) / 2) ^ 2 * b * b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  refine ⟨C * (1 + a), by positivity, ?_⟩
  have hMem : ∀ᶠ x in 𝓝[K] p, x ∈ K := self_mem_nhdsWithin
  filter_upwards [hP, hMem] with x hLocal hx
  let Y := x.1
  let N := idealSlowLateral τ x.1 x.2
  let S := slowDefectRoot x
  let R := slowPolarRoot x
  obtain ⟨hN, hS, hR, hNlow, hSlow, _, _, _, hR2, hCompare, _, _⟩ := strictSlowDomain_root_data hτ hc (hD hx)
  have hCap := hB x hx
  have hg := hLocal Y hR hN hS (show slowPolarFrame x = R⁻¹ * Y from rfl) hR2.symm hNlow hSlow
    hCompare hCap.lateral hCap.defectRoot hCap.lateralInverse hCap.polarInverse hCap.feedforward
  let gY := ∑ i, ∑ j, (strictSlowGradY A Y N) i j ^ 2
  let gD := ∑ i, ∑ j, (N - S) i j ^ 2
  let j := ∑ i, ∑ j, (strictSlowGradT τ N S) i j ^ 2
  have hJ : j ≤ a * gD :=
    inverse_difference_smul_frobenius_sq_le ((1 - 2 * τ) / 2) hN hS hCap.lateralInverse hCap.defectInverse
  have hgY : 0 ≤ gY := by dsimp only [gY]; positivity
  have hgD : 0 ≤ gD := by dsimp only [gD]; positivity
  have hgap : |strictSlowEnergy τ A x - strictSlowEnergy τ A p| ≤ C * (gY + j) := by
    rw [hE₀, neg_mul, sub_neg_eq_add]
    change |potential τ A Y N S + _| ≤ C * (gY + j)
    exact hg
  have hRes := strictSlowResidual_sq τ A x
  change (strictSlowResidual τ A x) ^ 2 = gY + gD at hRes
  rw [hRes]
  refine hgap.trans ?_
  calc
    C * (gY + j) ≤ C * (gY + a * gD) := mul_le_mul_of_nonneg_left (add_le_add_left hJ _) hC
    _ ≤ C * ((1 + a) * (gY + gD)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith only [mul_nonneg ha hgY, hgD]
    _ = _ := by ring

/-- The state-space inequality gives the tail-filter hypothesis of the compact gradient theorem. -/
theorem strictSlow_energy_gap_along_tail {τ c b : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (hc : 0 < c) (hb : 0 ≤ b) {A : Weight n n} (hA : A.PosDef) {K : Set (State r n)}
    (hD : K ⊆ strictSlowDomain τ c) (hB : ∀ p ∈ K, SlowFrobeniusBounds τ b p)
    {z : ℝ → State r n} (hTail : ∀ᶠ t in atTop, z t ∈ K) (p : State r n) (hp : p ∈ K)
    (hzero : strictSlowResidual τ A p = 0) :
    ∃ C : ℝ, ∀ᶠ t in atTop ⊓ comap z (𝓝 p),
      |strictSlowEnergy τ A (z t) - strictSlowEnergy τ A p| ≤ C * (strictSlowResidual τ A (z t)) ^ 2 := by
  obtain ⟨C, _, hNear⟩ := strictSlow_local_energy_gap hτ hhalf hc hb hA hD hB hp hzero
  have hTo : Tendsto z (atTop ⊓ comap z (𝓝 p)) (𝓝[K] p) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_comap.mono_left inf_le_right, hTail.filter_mono inf_le_left⟩
  exact ⟨C, hTo.eventually hNear⟩

end HebbianPCA
