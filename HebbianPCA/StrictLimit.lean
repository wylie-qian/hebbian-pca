import HebbianPCA.FlowBasin
import HebbianPCA.LimitReconstruction
import HebbianPCA.SlowCompact

/-! Classification of a convergent strict compressed trajectory in the original variables. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

private theorem matrix_eq_zero_of_sum_sq {a b : ℕ} {X : Weight a b}
    (h : (∑ i, ∑ j, X i j ^ 2) = 0) : X = 0 := by
  have hRow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (X i j)))).mp h
  ext i j
  rw [Matrix.zero_apply]
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (X i l))).mp
    (hRow i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- The strict residual passes to any positive definite slow limit approached through
positive semidefinite square-root arguments. -/
theorem tendsto_strictSlowResidual {α : Type*} {l : Filter α} {τ : ℝ} (A : Weight n n)
    {z : α → State r n} {p : State r n} (hz : Tendsto z l (𝓝 p))
    (hP : (slowLateralSquare τ p).PosDef) (hT : p.2.PosDef)
    (hNear : ∀ᶠ t in l, (slowLateralSquare τ (z t)).PosSemidef ∧ (z t).2.PosSemidef) :
    Tendsto (fun t => strictSlowResidual τ A (z t)) l (𝓝 (strictSlowResidual τ A p)) := by
  let N (x : State r n) := psdSquareRoot (slowLateralSquare τ x)
  let S (x : State r n) := psdSquareRoot x.2
  have hN : Tendsto (fun t => N (z t)) l (𝓝 (N p)) :=
    tendsto_psdSquareRoot_of_posDef hP (((continuous_slowLateralSquare τ).tendsto p).comp hz)
      (hNear.mono fun _ ht => ht.1)
  have hS : Tendsto (fun t => S (z t)) l (𝓝 (S p)) :=
    tendsto_psdSquareRoot_of_posDef hT ((continuous_snd.tendsto p).comp hz)
      (hNear.mono fun _ ht => ht.2)
  have hNi := (continuousAt_matrix_inverse_posDef (psdSquareRoot_posDef hP)).tendsto.comp hN
  have hY := (continuous_fst.tendsto p).comp hz
  have hNY : Continuous (fun x : Weight r r × Weight r n => x.1 * x.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hYA : Continuous (fun Y : Weight r n => Y * A⁻¹) := continuous_id.matrix_mul continuous_const
  have hNiY : Tendsto (fun t => ((N (z t))⁻¹, (z t).1)) l (𝓝 ((N p)⁻¹, p.1)) := by
    rw [nhds_prod_eq]
    simpa only [Function.comp_apply] using hNi.prodMk hY
  have hG : Tendsto (fun t => (z t).1 * A⁻¹ - (N (z t))⁻¹ * (z t).1) l
      (𝓝 (p.1 * A⁻¹ - (N p)⁻¹ * p.1)) := by
    simpa only [Function.comp_apply] using
      ((hYA.tendsto p.1).comp hY).sub ((hNY.tendsto ((N p)⁻¹, p.1)).comp hNiY)
  have hGap := hN.sub hS
  have hSquares {a b : ℕ} : Continuous (fun X : Weight a b => ∑ i, ∑ j, X i j ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_apply_apply i j).pow 2
  have hSize : Continuous (fun x : State r n =>
      Real.sqrt ((∑ i, ∑ j, x.1 i j ^ 2) + (∑ i, ∑ j, x.2 i j ^ 2))) :=
    Real.continuous_sqrt.comp (((hSquares (a := r) (b := n)).comp continuous_fst).add
      ((hSquares (a := r) (b := r)).comp continuous_snd))
  have hPair : Tendsto (fun t => (strictSlowGradY A (z t).1 (N (z t)), N (z t) - S (z t))) l
      (𝓝 (strictSlowGradY A p.1 (N p), N p - S p)) := by
    rw [nhds_prod_eq]
    exact hG.prodMk hGap
  simpa only [Function.comp_apply, strictSlowResidual, strictSquareArgument, slowLateralSquare, N, S] using
    (hSize.tendsto (strictSlowGradY A p.1 (N p), N p - S p)).comp hPair

/-- Vanishing strict residual gives both critical equations and identifies the limiting
defect with the square of the lateral root. -/
theorem strictSlowLimit_critical {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosDef)
    {p : State r n} (hP : (slowLateralSquare τ p).PosDef) (hT : p.2.PosDef)
    (hZero : strictSlowResidual τ A p = 0) :
    let N := psdSquareRoot (slowLateralSquare τ p)
    N.PosDef ∧ p.1 * A = N * p.1 ∧ p.1 * p.1ᵀ = N * N ∧ p.2 = N * N := by
  let N := psdSquareRoot (slowLateralSquare τ p)
  let S := psdSquareRoot p.2
  let G := strictSlowGradY A p.1 N
  have hGnonneg : 0 ≤ ∑ i, ∑ j, G i j ^ 2 := by positivity
  have hGapNonneg : 0 ≤ ∑ i, ∑ j, (N - S) i j ^ 2 := by positivity
  have hSum := Real.sq_sqrt (add_nonneg hGnonneg hGapNonneg)
  change strictSlowResidual τ A p ^ 2 = _ at hSum
  rw [hZero, zero_pow (by decide : 2 ≠ 0)] at hSum
  have hG : p.1 * A⁻¹ = N⁻¹ * p.1 :=
    sub_eq_zero.mp (matrix_eq_zero_of_sum_sq (show (∑ i, ∑ j, G i j ^ 2) = 0 by linarith))
  have hNS : N = S := sub_eq_zero.mp (matrix_eq_zero_of_sum_sq
    (show (∑ i, ∑ j, (N - S) i j ^ 2) = 0 by linarith))
  have hN := psdSquareRoot_posDef hP
  have hTsq : p.2 = N * N := by
    rw [hNS]
    exact (psdSquareRoot_sq hT.posSemidef).symm
  have hNsq : N * N = slowLateralSquare τ p := psdSquareRoot_sq hP.posSemidef
  have hXA : p.1 * A = N * p.1 := calc
    _ = (N * (N⁻¹ * p.1)) * A := by
      rw [Matrix.mul_nonsing_inv_cancel_left N p.1 hN.det_pos.ne'.isUnit]
    _ = N * (p.1 * A⁻¹ * A) := by rw [Matrix.mul_assoc, hG]
    _ = _ := by rw [Matrix.nonsing_inv_mul_cancel_right A p.1 hA.det_pos.ne'.isUnit]
  refine ⟨hN, hXA, ?_, hTsq⟩
  change p.1 * p.1ᵀ = N * N
  calc
    _ = (2 * τ) • slowLateralSquare τ p + (1 - 2 * τ) • p.2 :=
      (slowLateralSquare_combination hτ p).symm
    _ = (2 * τ) • (N * N) + (1 - 2 * τ) • (N * N) :=
      congrArg₂ (fun P T : Weight r r => (2 * τ) • P + (1 - 2 * τ) • T) hNsq.symm hTsq
    _ = _ := by rw [← add_smul, show 2 * τ + (1 - 2 * τ) = 1 by ring, one_smul]

/-- A compressed point limit with vanishing strict residual lifts to an original equilibrium
or to a point on the singular face of the extended flow. -/
theorem IsSolution.limit_equilibrium_or_boundary_of_strict_slow_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hKpsd : Klimit.PosSemidef) (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {p : State r n}
    (hSlow : Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 p))
    (hRes : Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t,
      compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 0)) :
    (∃ s : State k n, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) := by
  let z (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  obtain ⟨c, hc, hFloors⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  have hCoordFloors : ∀ᶠ t in atTop, ((z t).2 - c • (1 : Weight r r)).PosSemidef ∧
      (slowLateralSquare τ (z t) - c • (1 : Weight r r)).PosSemidef := by
    filter_upwards [hFloors, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
    simpa only [z, slowLateralSquare_eq_compressed_square hτ hhalf V (W t) (h t ht₀).1] using ht
  have hTclosed : IsClosed {x : State r n | (x.2 - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage (continuous_snd.sub continuous_const)
  have hPclosed : IsClosed {x : State r n | (slowLateralSquare τ x - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage ((continuous_slowLateralSquare τ).sub continuous_const)
  have hT : p.2.PosDef := posDef_of_positive_matrix_floor hc
    (hTclosed.mem_of_tendsto hSlow (hCoordFloors.mono fun _ ht => ht.1))
  have hP : (slowLateralSquare τ p).PosDef := posDef_of_positive_matrix_floor hc
    (hPclosed.mem_of_tendsto hSlow (hCoordFloors.mono fun _ ht => ht.2))
  have hNear : ∀ᶠ t in atTop, (slowLateralSquare τ (z t)).PosSemidef ∧ (z t).2.PosSemidef :=
    hCoordFloors.mono fun _ ht => ⟨(posDef_of_positive_matrix_floor hc ht.2).posSemidef,
      (posDef_of_positive_matrix_floor hc ht.1).posSemidef⟩
  have hZero := tendsto_nhds_unique (tendsto_strictSlowResidual A hSlow hP hT hNear) hRes
  obtain ⟨hN, hXA, hGram, hTsq⟩ := strictSlowLimit_critical hτ hA hP hT hZero
  have hX := (continuous_fst.tendsto p).comp hSlow
  have hTlim := (continuous_snd.tendsto p).comp hSlow
  rw [hTsq] at hTlim
  have hP2 := h.projected_gram_limit_of_slow_coordinates hτ hhalf V hGram hX hTlim
  rcases h.limit_equilibrium_or_boundary_of_projected_gram_limit hτ hhalf.le hκ hA hC hCs hK hKpsd
      hdom U V hU hV hKV hproj hN hXA hGram hX hP2 with hi | ⟨y, hy, hclock, hpsd, hne, hkill, _⟩
  · exact Or.inl ⟨_, hi⟩
  · exact Or.inr ⟨y, ⟨hclock, hpsd, hne, hkill⟩, hy⟩

/-- The limiting scaled inverse determines a complementary frame. When its kernel is
empty, the projected trajectory is constant on a zero-dimensional state space. -/
theorem IsSolution.limit_equilibrium_or_boundary_of_strict_projected_convergence {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M)
    (hConvergence : ∀ {r d : ℕ} {κ : ℝ}, 0 < r → 0 < κ → ∀ {Klimit : Weight k k},
      Tendsto (scaledInverse τ M) atTop (𝓝 Klimit) →
      (∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef) →
      ∀ (U : Weight k d) (V : Weight k r), (Klimit - κ • (U * Uᵀ)).PosSemidef →
        Vᵀ * V = 1 → Klimit * V = 0 → U * Uᵀ + V * Vᵀ = 1 →
      ∃ p : State r n, Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))))
        atTop (𝓝 p) ∧ Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t,
          compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 0)) :
    (∃ s : State k n, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) := by
  obtain ⟨Klimit, hKpsd, hK, hdom⟩ := h.scaledInverse_tendsto hτ hA.posSemidef
  obtain ⟨r, d, U, V, κ, hκ, _, hV, _, hproj, hKV, hU⟩ := exists_kernel_range_frames hKpsd
  let z (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  have hSlow : ∃ p : State r n, Tendsto z atTop (𝓝 p) ∧
      Tendsto (fun t => strictSlowResidual τ A (z t)) atTop (𝓝 0) := by
    by_cases hr : 0 < r
    · exact hConvergence hr hκ hK hdom U V hU hV hKV hproj
    · have h0 := Nat.eq_zero_of_not_pos hr
      subst r
      refine ⟨(0, 0), tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _), ?_⟩
      exact tendsto_const_nhds.congr fun _ => by simp [strictSlowResidual]
  obtain ⟨p, hp, hRes⟩ := hSlow
  exact h.limit_equilibrium_or_boundary_of_strict_slow_limit hτ hhalf hκ hA hC hCs hK hKpsd
    hdom U V hU hV hKV hproj hp hRes

end HebbianPCA
