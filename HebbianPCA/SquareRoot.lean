import HebbianPCA.CompressedError
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Continuity and the trace derivative of positive matrix square roots. -/

open Asymptotics Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k : ℕ}

/-- The positive semidefinite square root on its natural domain, extended by zero elsewhere. -/
noncomputable def psdSquareRoot (A : Weight k k) : Weight k k := by
  classical
  exact if h : A.PosSemidef then h.sqrt else 0

theorem psdSquareRoot_posSemidef (A : Weight k k) : (psdSquareRoot A).PosSemidef := by
  classical
  unfold psdSquareRoot
  split
  · rename_i h
    exact h.posSemidef_sqrt
  · exact Matrix.PosSemidef.zero

theorem psdSquareRoot_sq {A : Weight k k} (hA : A.PosSemidef) :
    psdSquareRoot A * psdSquareRoot A = A := by
  classical
  rw [psdSquareRoot, dif_pos hA]
  simpa only [pow_two] using hA.sq_sqrt

theorem psdSquareRoot_posDef {A : Weight k k} (hA : A.PosDef) : (psdSquareRoot A).PosDef := by
  obtain ⟨a, ha, hlow⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  apply posDef_of_square_floor (psdSquareRoot_posSemidef A) (Real.sqrt_pos.mpr ha)
  rw [psdSquareRoot_sq hA.posSemidef, Real.sq_sqrt ha.le]
  exact hlow

/-- A floor on the square of a positive semidefinite matrix gives the corresponding floor
on the matrix itself. -/
theorem root_floor_of_square_floor {N : Weight k k} (hN : N.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight k k)).PosSemidef) :
    (N - c • (1 : Weight k k)).PosSemidef := by
  let e := hN.isHermitian.eigenvalues
  let U : Weight k k := hN.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, ← Matrix.star_eq_conjTranspose] using
      unitary.coe_mul_star_self hN.isHermitian.eigenvectorUnitary
  have hSpec : N = U * Matrix.diagonal e * Uᴴ := by
    simpa only [U, e, RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose] using
      hN.isHermitian.spectral_theorem
  have he (i : Fin k) : c ≤ e i := by
    let v : Fin k → ℝ := hN.isHermitian.eigenvectorBasis i
    have hv : v ≠ 0 := hN.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    have hEval : N *ᵥ v = e i • v := hN.isHermitian.mulVec_eigenvectorBasis i
    have hEval₂ : (N * N) *ᵥ v = (e i ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hEval, Matrix.mulVec_smul, hEval, smul_smul, pow_two]
    have hq := hfloor.2 v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hEval₂,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sub_mul] at hq
    have hnorm : 0 < dotProduct (star v) v := by
      simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight k k).PosDef).2 v hv
    exact (sq_le_sq₀ hc (hN.eigenvalues_nonneg i)).mp
      (sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hnorm))
  have hDiag : (Matrix.diagonal (fun i => e i - c)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (he i)
  have hShift : Matrix.diagonal (fun _ : Fin k => c) = c • (1 : Weight k k) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have h := hDiag.mul_mul_conjTranspose_same U
  rw [← Matrix.diagonal_sub e (fun _ => c), hShift, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hSpec] at h
  exact h

/-- Convergence through positive semidefinite matrices to a positive definite point is
preserved by the positive square root. -/
theorem tendsto_psdSquareRoot_of_posDef {α : Type*} {l : Filter α} {X : α → Weight k k}
    {X₀ : Weight k k} (h₀ : X₀.PosDef) (hX : Tendsto X l (𝓝 X₀))
    (hPSD : ∀ᶠ t in l, (X t).PosSemidef) :
    Tendsto (fun t => psdSquareRoot (X t)) l (𝓝 (psdSquareRoot X₀)) := by
  let R₀ := psdSquareRoot X₀
  have hR₀ := psdSquareRoot_posDef h₀
  have hRs : R₀.IsSymm := by simpa using hR₀.isHermitian.eq
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hR₀
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε * c / ((k : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : (k : ℝ) * δ / c < ε := by
    have he : (k : ℝ) * δ / c = ε * (k : ℝ) / ((k : ℝ) + 1) := by
      dsimp [δ]
      field_simp [hc.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [he]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])
  have hEv : ∀ᶠ t in l, ∀ a b, |X t a b - X₀ a b| ≤ δ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have h := Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hX a) b) δ hδ
    exact h.mono fun t ht => by simpa only [Real.dist_eq] using ht.le
  filter_upwards [hPSD, hEv] with t hpt hClose
  rw [Real.dist_eq]
  change |(psdSquareRoot (X t) - R₀) i j| < ε
  have hSquare : ∀ a b,
      |(psdSquareRoot (X t) * psdSquareRoot (X t) - R₀ * R₀) a b| ≤ δ := by
    rw [psdSquareRoot_sq hpt, psdSquareRoot_sq h₀.posSemidef]
    exact hClose
  exact (square_root_sub_entry_le hRs (psdSquareRoot_posSemidef _) hc hδ.le hfloor hSquare i j).trans_lt hδbound

/-- A trace identity that separates the linear part of the square root from a quadratic
remainder. -/
theorem trace_root_sub_linear (R : Weight k k) {R₀ : Weight k k} (hR₀ : R₀.PosDef) :
    Matrix.trace R = Matrix.trace R₀ + (1 / 2 : ℝ) *
      (Matrix.trace (R₀⁻¹ * (R * R - R₀ * R₀)) - Matrix.trace (R₀⁻¹ * ((R - R₀) * (R - R₀)))) := by
  let D := R - R₀
  have hProd : R * R - R₀ * R₀ = R₀ * D + D * R₀ + D * D := by
    dsimp [D]
    noncomm_ring
  have hFirst : Matrix.trace (R₀⁻¹ * (R₀ * D)) = Matrix.trace D := by
    rw [Matrix.nonsing_inv_mul_cancel_left R₀ D hR₀.det_pos.ne'.isUnit]
  have hSecond : Matrix.trace (R₀⁻¹ * (D * R₀)) = Matrix.trace D := by
    rw [Matrix.trace_mul_cycle', Matrix.mul_nonsing_inv_cancel_left R₀ D hR₀.det_pos.ne'.isUnit]
  rw [hProd]
  simp only [Matrix.mul_add, Matrix.trace_add, hFirst, hSecond]
  change Matrix.trace R = _ + _ * (Matrix.trace D + Matrix.trace D + _ - _)
  simp only [D, Matrix.trace_sub]
  ring

/-- The trace of the square root along a curve differentiates as
`(1/2) * trace (sqrt (X(t₀))⁻¹ * X'(t₀))` at a positive definite point. Square roots along the
curve only need positive semidefiniteness in the relative neighborhood. -/
theorem hasDerivWithinAt_trace_psdSquareRoot {X : ℝ → Weight k k} {J : Weight k k}
    {s : Set ℝ} {t₀ : ℝ} (h₀ : (X t₀).PosDef)
    (hPSD : ∀ᶠ t in 𝓝[s] t₀, (X t).PosSemidef)
    (hD : ∀ i j, HasDerivWithinAt (fun t => X t i j) (J i j) s t₀) :
    HasDerivWithinAt (fun t => Matrix.trace (psdSquareRoot (X t)))
      ((1 / 2 : ℝ) * Matrix.trace ((psdSquareRoot (X t₀))⁻¹ * J)) s t₀ := by
  let R := fun t => psdSquareRoot (X t)
  let R₀ := R t₀
  let Δ := fun t => R t - R₀
  let lin := fun t => Matrix.trace (R₀⁻¹ * (X t - X t₀))
  let rem := fun t => Matrix.trace (R₀⁻¹ * (Δ t * Δ t))
  have hR₀ : R₀.PosDef := psdSquareRoot_posDef h₀
  have hRs : R₀.IsSymm := by simpa using hR₀.isHermitian.eq
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hR₀
  have hd : HasDerivWithinAt (fun t i j => X t i j) (fun i j => J i j) s t₀ :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => hD i j
  have hXrate : (fun t => (fun i j => X t i j) - (fun i j => X t₀ i j))
      =O[𝓝[s] t₀] (fun t => t - t₀) := HasDerivAtFilter.isBigO_sub hd
  obtain ⟨C, hC⟩ := hXrate.bound
  have hRootRate (i j : Fin k) : (fun t => Δ t i j) =O[𝓝[s] t₀] (fun t => t - t₀) := by
    refine IsBigO.of_bound ((k : ℝ) * max C 0 / c) ?_
    filter_upwards [hC, hPSD] with t ht hPt
    let δ := max C 0 * |t - t₀|
    have hδ : 0 ≤ δ := mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hClose (a b : Fin k) : |(R t * R t - R₀ * R₀) a b| ≤ δ := by
      dsimp only [R, R₀]
      rw [psdSquareRoot_sq hPt, psdSquareRoot_sq h₀.posSemidef]
      let V : Fin k → Fin k → ℝ := (fun i j => X t i j) - (fun i j => X t₀ i j)
      have hVa := (norm_le_pi_norm (V a) b).trans (norm_le_pi_norm V a)
      have hVa' : ‖V‖ ≤ C * |t - t₀| := by simpa only [V, Real.norm_eq_abs] using ht
      have h := (hVa.trans hVa').trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
      simpa only [V, Pi.sub_apply, Matrix.sub_apply, Real.norm_eq_abs, δ] using h
    have hδ' := square_root_sub_entry_le hRs (psdSquareRoot_posSemidef (X t)) hc hδ hfloor hClose i j
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    change |(R t - R₀) i j| ≤ _
    exact hδ'.trans_eq (by dsimp [δ]; ring)
  have hPow : (fun t : ℝ => (t - t₀) * (t - t₀)) =o[𝓝[s] t₀] (fun t => t - t₀) := by
    have hp : (fun t : ℝ => (t - t₀) ^ 2) =o[𝓝[s] t₀] (fun t => t - t₀) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (isLittleO_pow_sub_sub t₀ (m := 2) (by norm_num)).mono nhdsWithin_le_nhds
    simpa only [pow_two] using hp
  have hRemLittle : rem =o[𝓝[s] t₀] (fun t => t - t₀) := by
    simp only [rem, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    apply IsLittleO.sum
    intro i _
    apply IsLittleO.sum
    intro j _
    apply IsLittleO.sum
    intro a _
    exact (((hRootRate j a).mul (hRootRate a i)).trans_isLittleO hPow).const_mul_left (R₀⁻¹ i j)
  have hRem : HasDerivWithinAt rem 0 s t₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have hZero : rem t₀ = 0 := by
      simp only [rem, Δ, R₀, sub_self, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    simpa only [hZero, smul_zero, sub_zero] using hRemLittle
  have hLin : HasDerivWithinAt lin (Matrix.trace (R₀⁻¹ * J)) s t₀ := by
    simp only [lin, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
        ((hD j i).sub_const (X t₀ j i)).const_mul (R₀⁻¹ i j)
  have hCombined : HasDerivWithinAt (fun t => Matrix.trace R₀ + (1 / 2 : ℝ) * (lin t - rem t))
      ((1 / 2 : ℝ) * Matrix.trace (R₀⁻¹ * J)) s t₀ := by
    simpa only [sub_zero] using (((hLin.sub hRem).const_mul (1 / 2 : ℝ)).const_add (Matrix.trace R₀))
  refine hCombined.congr_of_eventuallyEq (hPSD.mono fun t ht => ?_) ?_
  · have h := trace_root_sub_linear (R t) hR₀
    change Matrix.trace (R t) = _
    simpa only [lin, rem, Δ, R, R₀, psdSquareRoot_sq ht, psdSquareRoot_sq h₀.posSemidef] using h
  · have h := trace_root_sub_linear R₀ hR₀
    change Matrix.trace R₀ = _
    simpa only [lin, rem, Δ, R, R₀, psdSquareRoot_sq h₀.posSemidef] using h

end HebbianPCA
