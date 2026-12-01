import HebbianPCA.BoundaryField
import HebbianPCA.GlobalFlow
import Mathlib.Analysis.Matrix
import Mathlib.Data.Matrix.Bilinear

/-! The initialization change of coordinates for the polynomial extension. -/

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- Admissible matrix coordinates paired with a strictly positive reciprocal clock. -/
def positiveClockCoordinates (k n : ℕ) : Set (ExtendedCoordinates k n) :=
  admissibleCoordinates k n ×ˢ Ioi 0

theorem isOpen_positiveClockCoordinates (k n : ℕ) : IsOpen (positiveClockCoordinates k n) :=
  (isOpen_admissibleCoordinates k n).prod isOpen_Ioi

/-- Transform `(W, M, r)` to `(M⁻¹ W C, r M⁻¹, r)` in independent coordinates. -/
noncomputable def extendedInitialCoordinates (C : Weight n n) (z : ExtendedCoordinates k n) :
    ExtendedCoordinates k n :=
  let M := symOf z.1.2
  let W := Matrix.of z.1.1
  (encodeWeights (M⁻¹ * W * C) (z.2 • M⁻¹), z.2)

/-- Recover `(W, M, r)` using `M = r K⁻¹` and `W = M G C⁻¹`. -/
noncomputable def decodeExtendedInitial (C : Weight n n) (z : ExtendedCoordinates k n) :
    ExtendedCoordinates k n :=
  let K := symOf z.1.2
  let G := Matrix.of z.1.1
  let M := z.2 • K⁻¹
  (encodeWeights (M * G * C⁻¹) M, z.2)

theorem extendedInitialCoordinates_lateral (C : Weight n n) (z : ExtendedCoordinates k n) :
    symOf (extendedInitialCoordinates C z).1.2 = z.2 • (symOf z.1.2)⁻¹ := by
  change symOf (fun ij : UpperTriangular k => (z.2 • (symOf z.1.2)⁻¹) ij.1.1 ij.1.2) = _
  apply symOf_restrict_upper
  change (z.2 • (symOf z.1.2)⁻¹)ᵀ = z.2 • (symOf z.1.2)⁻¹
  rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, (symOf_isSymm z.1.2).eq]

theorem extendedInitialCoordinates_mapsTo (C : Weight n n) :
    MapsTo (extendedInitialCoordinates (k := k) C) (positiveClockCoordinates k n)
      (positiveClockCoordinates k n) := by
  intro z hz
  have hM : (symOf z.1.2).PosDef := hz.1
  change (symOf (extendedInitialCoordinates C z).1.2).PosDef ∧ 0 < z.2
  refine ⟨?_, hz.2⟩
  rw [extendedInitialCoordinates_lateral]
  refine ⟨?_, fun v hv => ?_⟩
  · change (z.2 • (symOf z.1.2)⁻¹)ᴴ = z.2 • (symOf z.1.2)⁻¹
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_nonsing_inv, (symOf_isSymm z.1.2).eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos hz.2 (hM.inv.2 v hv)

/-- The formula for the inverse recovers the source coordinates on the whole positive-clock
domain. The covariance factor only needs to be invertible. -/
theorem decode_extendedInitialCoordinates {C : Weight n n} (hC : IsUnit C.det)
    {z : ExtendedCoordinates k n} (hz : z ∈ positiveClockCoordinates k n) :
    decodeExtendedInitial C (extendedInitialCoordinates C z) = z := by
  let M := symOf z.1.2
  let W := Matrix.of z.1.1
  have hM : M.PosDef := hz.1
  have hr : 0 < z.2 := hz.2
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hKinv : (z.2 • M⁻¹)⁻¹ = z.2⁻¹ • M := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
      Matrix.mul_nonsing_inv M hMd]
  have hMrecover : z.2 • (z.2 • M⁻¹)⁻¹ = M := by
    rw [hKinv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hWrecover : M * (M⁻¹ * W * C) * C⁻¹ = W := by
    rw [← Matrix.mul_assoc M (M⁻¹ * W) C, Matrix.mul_nonsing_inv_cancel_left M W hMd,
      Matrix.mul_nonsing_inv_cancel_right C W hC]
  have hG : Matrix.of (extendedInitialCoordinates C z).1.1 = M⁻¹ * W * C := rfl
  have hClock : (extendedInitialCoordinates C z).2 = z.2 := rfl
  unfold decodeExtendedInitial
  dsimp only
  rw [extendedInitialCoordinates_lateral, hG, hClock]
  change (encodeWeights ((z.2 • (z.2 • M⁻¹)⁻¹) * (M⁻¹ * W * C) * C⁻¹)
    (z.2 • (z.2 • M⁻¹)⁻¹), z.2) = z
  rw [hMrecover, hWrecover]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext ij
      exact dif_pos ij.2
  · rfl

section Smoothness

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

private def symOfLinear (k : ℕ) : (UpperTriangular k → ℝ) →ₗ[ℝ] Weight k k where
  toFun := symOf
  map_add' u v := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
  map_smul' c u := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]

private theorem contDiff_read_lateral (k n : ℕ) :
    ContDiff ℝ 1 (fun z : ExtendedCoordinates k n => symOf z.1.2) :=
  (symOfLinear k).toContinuousLinearMap.contDiff.comp (contDiff_snd.comp contDiff_fst)

private theorem contDiff_read_feedforward (k n : ℕ) :
    ContDiff ℝ 1 (fun z : ExtendedCoordinates k n => Matrix.of z.1.1) := by
  let L : (Fin k → Fin n → ℝ) →L[ℝ] Weight k n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.comp (contDiff_fst.comp contDiff_fst)

private theorem contDiffAt_inverse_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {z : E} (hX : ContDiffAt ℝ 1 X z) (h : IsUnit (X z)) :
    ContDiffAt ℝ 1 (fun p => (X p)⁻¹) z := by
  obtain ⟨u, hu⟩ := h
  have hi : ContDiffAt ℝ 1 (fun M : Weight k k => M⁻¹) (X z) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse, ← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp z hX

private theorem contDiffAt_matrix_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {X : E → Weight a b} {Y : E → Weight b c} {z : E}
    (hX : ContDiffAt ℝ 1 X z) (hY : ContDiffAt ℝ 1 Y z) :
    ContDiffAt ℝ 1 (fun p => X p * Y p) z := by
  let L : Weight a b →L[ℝ] Weight b c →L[ℝ] Weight a c := (mulLinearMap ℝ).mkContinuous₂ 1
    (fun J K => by simpa only [one_mul] using Matrix.frobenius_norm_mul J K)
  have hL : ContDiffAt ℝ 1 L (X z) := L.contDiff.contDiffAt
  exact (hL.comp z hX).clm_apply hY

private theorem contDiffAt_encode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → Weight k n} {M : E → Weight k k} {z : E}
    (hW : ContDiffAt ℝ 1 W z) (hM : ContDiffAt ℝ 1 M z) :
    ContDiffAt ℝ 1 (fun p => encodeWeights (W p) (M p)) z := by
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    let L : Weight k n →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hL : ContDiffAt ℝ 1 L (W z) := L.contDiff.contDiffAt
    exact hL.comp z hW
  · refine contDiffAt_pi.mpr fun ij => ?_
    let L : Weight k k →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ ij.1.1 ij.1.2).toContinuousLinearMap
    have hL : ContDiffAt ℝ 1 L (M z) := L.contDiff.contDiffAt
    exact hL.comp z hM

theorem contDiffAt_extendedInitialCoordinates (C : Weight n n) {z : ExtendedCoordinates k n}
    (hz : z ∈ positiveClockCoordinates k n) : ContDiffAt ℝ 1 (extendedInitialCoordinates C) z := by
  have hPos : (symOf z.1.2).PosDef := hz.1
  have hInverse := contDiffAt_inverse_matrix (contDiff_read_lateral k n).contDiffAt hPos.isUnit
  have hFeed := (contDiff_read_feedforward k n).contDiffAt (x := z)
  have hFilter := contDiffAt_matrix_product (contDiffAt_matrix_product hInverse hFeed)
    (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ExtendedCoordinates k n => C) z)
  have hScaled := contDiffAt_snd.smul hInverse
  exact (contDiffAt_encode hFilter hScaled).prodMk contDiffAt_snd

theorem contDiffAt_decodeExtendedInitial (C : Weight n n) {z : ExtendedCoordinates k n}
    (hz : z ∈ positiveClockCoordinates k n) : ContDiffAt ℝ 1 (decodeExtendedInitial C) z := by
  have hPos : (symOf z.1.2).PosDef := hz.1
  have hInverse := contDiffAt_inverse_matrix (contDiff_read_lateral k n).contDiffAt hPos.isUnit
  have hM := contDiffAt_snd.smul hInverse
  have hW := contDiffAt_matrix_product (contDiffAt_matrix_product hM (contDiff_read_feedforward k n).contDiffAt)
    (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ExtendedCoordinates k n => C⁻¹) z)
  exact (contDiffAt_encode hW hM).prodMk contDiffAt_snd

end Smoothness

/-- The initialization change of coordinates is locally inverse Lipschitz throughout the
positive-clock domain. -/
theorem extendedInitialCoordinates_locally_inverse_lipschitz {C : Weight n n} (hC : IsUnit C.det)
    {z : ExtendedCoordinates k n} (hz : z ∈ positiveClockCoordinates k n) :
    ∃ B : Set (ExtendedCoordinates k n), IsOpen B ∧ z ∈ B ∧ ∃ L : ℝ≥0,
      ∀ x ∈ B ∩ positiveClockCoordinates k n, ∀ y ∈ B ∩ positiveClockCoordinates k n,
        dist x y ≤ (L : ℝ) * dist (extendedInitialCoordinates C x) (extendedInitialCoordinates C y) := by
  have hTarget := extendedInitialCoordinates_mapsTo C hz
  obtain ⟨L, V, hV, hLip⟩ := (contDiffAt_decodeExtendedInitial C hTarget).exists_lipschitzOnWith
  have hPre : extendedInitialCoordinates C ⁻¹' V ∈ 𝓝 z :=
    (contDiffAt_extendedInitialCoordinates C hz).continuousAt hV
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨ball z δ, isOpen_ball, mem_ball_self hδ, L, fun x hx y hy => ?_⟩
  have h := hLip.dist_le_mul _ (hB hx.1) _ (hB hy.1)
  simpa only [decode_extendedInitialCoordinates hC hx.2, decode_extendedInitialCoordinates hC hy.2] using h

open MeasureTheory in
/-- A Lebesgue-null set in the extended space pulls back to a null set in the product of the
original independent initial coordinates and the positive clock. -/
theorem extendedInitialCoordinates_null_preimage {C : Weight n n} (hC : IsUnit C.det)
    {Z : Set (ExtendedCoordinates k n)} (hZ : volume Z = 0) :
    volume (positiveClockCoordinates k n ∩ extendedInitialCoordinates C ⁻¹' Z) = 0 := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ExtendedCoordinates k n)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) (volume : Measure ℝ)
  exact null_preimage_on_of_locally_dist_le volume volume rfl
    (fun _ hz => extendedInitialCoordinates_locally_inverse_lipschitz hC hz) hZ

end HebbianPCA
