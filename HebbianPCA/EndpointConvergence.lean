import HebbianPCA.CompactEnergy
import HebbianPCA.GradientInequality
import HebbianPCA.LimitReconstruction
import HebbianPCA.SlowCompact
import Mathlib.Analysis.Matrix

/-! Energy and deterministic convergence for the equal-timescale endpoint. -/

open Filter Set
open scoped BigOperators Matrix Topology

namespace HebbianPCA

variable {k n r d : ℕ}

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem idealEndpointLateral_eq_psdSquareRoot (X : Weight r n) :
    idealEndpointLateral X = psdSquareRoot (X * Xᵀ) := rfl

private theorem endpoint_gram_posSemidef (X : Weight r n) : (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X

private theorem endpoint_lateral_sq (X : Weight r n) :
    idealEndpointLateral X * idealEndpointLateral X = X * Xᵀ := by
  rw [idealEndpointLateral_eq_psdSquareRoot, psdSquareRoot_sq (endpoint_gram_posSemidef X)]

/-- Analytic energy on the full-row-rank endpoint coordinates. -/
noncomputable def endpointEnergy (A : Weight n n) (X : Weight r n) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (X * A⁻¹ * Xᵀ) - Matrix.trace (idealEndpointLateral X)

/-- The endpoint energy's feedforward residual in the Frobenius pairing. -/
noncomputable def endpointResidual (A : Weight n n) (X : Weight r n) : Weight r n :=
  X * A⁻¹ - (idealEndpointLateral X)⁻¹ * X

/-- Frobenius size of the endpoint residual. -/
noncomputable def endpointResidualSize (A : Weight n n) (X : Weight r n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (endpointResidual A X i j) ^ 2)

private theorem endpoint_trace_derivative {X : ℝ → Weight r r} {H : Weight r r}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (H i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (X u)) (Matrix.trace H) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hX i i

/-- The derivative of endpoint energy paired with an arbitrary feedforward rate. -/
theorem hasDerivWithinAt_endpointEnergy {A : Weight n n} (hA : A.PosDef)
    {X : ℝ → Weight r n} {J : Weight r n} {s : Set ℝ} {t : ℝ}
    (hGram : (X t * (X t)ᵀ).PosDef)
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (J i j) s t) :
    HasDerivWithinAt (fun u => endpointEnergy A (X u))
      (Matrix.trace (endpointResidual A (X t) * Jᵀ)) s t := by
  let Y := X t
  let N := idealEndpointLateral Y
  have hN : N.PosDef := by
    rw [show N = psdSquareRoot (Y * Yᵀ) from idealEndpointLateral_eq_psdSquareRoot Y]
    exact psdSquareRoot_posDef hGram
  have hXA (i : Fin r) (j : Fin n) : HasDerivWithinAt (fun u => (X u * A⁻¹) i j)
      ((J * A⁻¹) i j) s t := by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply
      (Y' := (0 : Weight n n)) hX (fun a b => hasDerivWithinAt_const t s (A⁻¹ a b)) i j
  have hXT (i : Fin n) (j : Fin r) : HasDerivWithinAt (fun u => (X u)ᵀ i j) (Jᵀ i j) s t :=
    hX j i
  have hKinetic := (endpoint_trace_derivative (hasDerivWithinAt_matrix_mul_apply hXA hXT)).const_mul
    (1 / 2 : ℝ)
  have hRoot := hasDerivWithinAt_trace_psdSquareRoot hGram
    (Eventually.of_forall fun u => endpoint_gram_posSemidef (X u))
    (hasDerivWithinAt_matrix_mul_apply hX hXT)
  have hAinv : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hNinv : N⁻¹ᵀ = N⁻¹ := by simpa using hN.inv.isHermitian.eq
  have hKineticPair : Matrix.trace (J * A⁻¹ * Yᵀ) = Matrix.trace (Y * A⁻¹ * Jᵀ) := by
    rw [← Matrix.trace_transpose (J * A⁻¹ * Yᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAinv, Matrix.mul_assoc]
  have hRootPair : Matrix.trace (N⁻¹ * (J * Yᵀ)) = Matrix.trace ((N⁻¹ * Y) * Jᵀ) := by
    rw [← Matrix.trace_transpose (N⁻¹ * (J * Yᵀ))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hNinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y Jᵀ N⁻¹, Matrix.trace_mul_comm _ N⁻¹]
  have hSlope : (1 / 2 : ℝ) * Matrix.trace (J * A⁻¹ * Yᵀ + Y * A⁻¹ * Jᵀ) -
      (1 / 2 : ℝ) * Matrix.trace (N⁻¹ * (J * Yᵀ + Y * Jᵀ)) =
      Matrix.trace (endpointResidual A Y * Jᵀ) := by
    rw [Matrix.trace_add, hKineticPair, Matrix.mul_add, Matrix.trace_add, hRootPair,
      ← Matrix.mul_assoc N⁻¹ Y Jᵀ]
    simp only [endpointResidual, ← show N = idealEndpointLateral Y from rfl, Matrix.sub_mul,
      Matrix.trace_sub]
    ring
  have hout : HasDerivWithinAt (fun u => endpointEnergy A (X u))
      ((1 / 2 : ℝ) * Matrix.trace (J * A⁻¹ * Yᵀ + Y * A⁻¹ * Jᵀ) -
        (1 / 2 : ℝ) * Matrix.trace (N⁻¹ * (J * Yᵀ + Y * Jᵀ))) s t := by
    simpa only [endpointEnergy, ← idealEndpointLateral_eq_psdSquareRoot] using hKinetic.sub hRoot
  rw [hSlope] at hout
  exact hout

private theorem endpoint_residual_size_nonneg (A : Weight n n) (X : Weight r n) :
    0 ≤ endpointResidualSize A X := Real.sqrt_nonneg _

private theorem endpoint_residual_size_sq (A : Weight n n) (X : Weight r n) :
    endpointResidualSize A X ^ 2 = ∑ i, ∑ j, (endpointResidual A X i j) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem endpoint_residual_entry_le (A : Weight n n) (X : Weight r n) (i : Fin r) (j : Fin n) :
    |endpointResidual A X i j| ≤ endpointResidualSize A X := by
  apply abs_le_of_sq_le_sq _ (endpoint_residual_size_nonneg A X)
  rw [endpoint_residual_size_sq]
  exact entry_sq_le_frobenius_sq _ i j

private theorem endpoint_trace_cross_eq (L E : Weight r n) : Matrix.trace (L * Eᵀ) =
    ∑ i, ∑ j, L i j * E i j := rfl

private theorem endpoint_trace_posSemidef {P : Weight r r} (hP : P.PosSemidef) :
    0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, Matrix.mulVec_single_one, Matrix.transpose_apply, star_trivial,
    single_dotProduct, one_mul] using hP.2 (Pi.single i 1)

private theorem endpoint_trace_weighted_lower {A : Weight n n} {a : ℝ}
    (hFloor : (A - a • (1 : Weight n n)).PosSemidef) (L : Weight r n) :
    a * (∑ i, ∑ j, L i j ^ 2) ≤ Matrix.trace (L * A * Lᵀ) := by
  have h := endpoint_trace_posSemidef (hFloor.mul_mul_conjTranspose_same L)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, endpoint_trace_cross_eq L L, pow_two] using h

private theorem endpoint_ideal_eq_neg_residual (A : Weight n n) (hA : A.PosDef) (X : Weight r n) :
    idealSlowFeedforward A X (idealEndpointLateral X) =
      (-2 : ℝ) • (endpointResidual A X * A) := by
  simp only [idealSlowFeedforward, endpointResidual, Matrix.sub_mul,
    Matrix.nonsing_inv_mul_cancel_right A X hA.det_pos.ne'.isUnit]
  module

private theorem endpoint_perturbed_energy_bound {A : Weight n n} (hA : A.PosDef) {a : ℝ}
    (ha : 0 < a) (hFloor : (A - a • (1 : Weight n n)).PosSemidef)
    {B : ℝ} (X E : Weight r n) {t : ℝ}
    (hErr : ∀ i j, |E i j| ≤ B * Real.exp (-t)) :
    let J := idealSlowFeedforward A X (idealEndpointLateral X) + E
    let g := endpointResidualSize A X
    let b := (r : ℝ) * n * B
    Matrix.trace (endpointResidual A X * Jᵀ) ≤
      -(a * g ^ 2) + a * (b / (2 * a)) ^ 2 * Real.exp (-2 * t) := by
  let L := endpointResidual A X
  let g := endpointResidualSize A X
  let b := (r : ℝ) * n * B
  let e := Real.exp (-t)
  have hTrace : Matrix.trace (L * Eᵀ) ≤ b * g * e := by
    rw [endpoint_trace_cross_eq]
    calc
      _ ≤ ∑ i : Fin r, ∑ j : Fin n, g * (B * e) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (endpoint_residual_entry_le A X i j) (hErr i j) (abs_nonneg _)
            (endpoint_residual_size_nonneg A X))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
        ring
  have hWeighted : a * g ^ 2 ≤ Matrix.trace (L * A * Lᵀ) := by
    rw [endpoint_residual_size_sq]
    exact endpoint_trace_weighted_lower hFloor L
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hPair : Matrix.trace (L * (idealSlowFeedforward A X (idealEndpointLateral X) + E)ᵀ) =
      -2 * Matrix.trace (L * A * Lᵀ) + Matrix.trace (L * Eᵀ) := by
    rw [endpoint_ideal_eq_neg_residual A hA X]
    simp only [← show L = endpointResidual A X from rfl, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, hAs, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hb' : 2 * a * (b / (2 * a)) = b := by field_simp
  have hYoung : b * g * e ≤ a * g ^ 2 + a * (b / (2 * a)) ^ 2 * e ^ 2 := by
    have hSq := mul_nonneg ha.le (sq_nonneg (g - (b / (2 * a)) * e))
    have heq : a * (g - b / (2 * a) * e) ^ 2 =
        a * g ^ 2 - b * g * e + a * (b / (2 * a)) ^ 2 * e ^ 2 := by
      rw [← hb']
      field_simp [ha.ne']
      ring
    rw [heq] at hSq
    linarith only [hSq]
  have he : e ^ 2 = Real.exp (-2 * t) := by
    rw [show e = Real.exp (-t) from rfl, pow_two, ← Real.exp_add]
    congr 1
    ring
  change Matrix.trace (L * (idealSlowFeedforward A X (idealEndpointLateral X) + E)ᵀ) ≤
    -(a * g ^ 2) + a * (b / (2 * a)) ^ 2 * Real.exp (-2 * t)
  rw [hPair, ← he]
  linarith only [hWeighted, hTrace, hYoung]

private theorem endpoint_perturbed_speed_bound {A : Weight n n} (hA : A.PosDef) {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hAentry : ∀ i j, |A i j| ≤ R) (X E : Weight r n) {t : ℝ}
    (hErr : ∀ i j, |E i j| ≤ B * Real.exp (-t)) :
    ‖idealSlowFeedforward A X (idealEndpointLateral X) + E‖ ≤
      (2 * (n : ℝ) * R + B) * (endpointResidualSize A X + Real.exp (-t)) := by
  let g := endpointResidualSize A X
  let e := Real.exp (-t)
  let b := 2 * (n : ℝ) * R
  have hg := endpoint_residual_size_nonneg A X
  have he := Real.exp_nonneg (-t)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine (Matrix.norm_le_iff (mul_nonneg (add_nonneg hb hB) (add_nonneg hg he))).2 fun i j => ?_
  rw [endpoint_ideal_eq_neg_residual A hA X]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ |(-2 : ℝ) * (endpointResidual A X * A) i j| + |E i j| := abs_add_le _ _
    _ ≤ b * g + B * e := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have h := mul_le_mul_of_nonneg_left
        (matrix_entry_abs_mul_le (endpoint_residual_entry_le A X) hAentry i j) (by norm_num : 0 ≤ (2 : ℝ))
      apply add_le_add _ (hErr i j)
      refine h.trans_eq ?_
      dsimp [b, g]
      ring
    _ ≤ (b + B) * (g + e) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hg)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) he)

private theorem endpoint_residual_eq_zero_of_size {A : Weight n n} {X : Weight r n}
    (hZero : endpointResidualSize A X = 0) : endpointResidual A X = 0 := by
  ext i j
  have h := endpoint_residual_entry_le A X i j
  rw [hZero, abs_nonpos_iff] at h
  exact h

private theorem endpoint_crit_equations {A : Weight n n} (hA : A.PosDef) {X : Weight r n}
    (hGram : (X * Xᵀ).PosDef) (hZero : endpointResidualSize A X = 0) :
    let N := idealEndpointLateral X
    N.PosDef ∧ X * A = N * X ∧ X * Xᵀ = N * N := by
  let N := idealEndpointLateral X
  have hN : N.PosDef := by
    rw [show N = psdSquareRoot (X * Xᵀ) from idealEndpointLateral_eq_psdSquareRoot X]
    exact psdSquareRoot_posDef hGram
  have hZero' : X * A⁻¹ = N⁻¹ * X := sub_eq_zero.mp (endpoint_residual_eq_zero_of_size hZero)
  have hEq : (N⁻¹ * X) * A = X := by
    rw [← hZero', Matrix.nonsing_inv_mul_cancel_right A X hA.det_pos.ne'.isUnit]
  refine ⟨hN, ?_, (endpoint_lateral_sq X).symm⟩
  calc
    X * A = (N * (N⁻¹ * X)) * A := by rw [Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit]
    _ = N * X := by rw [Matrix.mul_assoc, hEq]

private theorem continuousAt_endpoint_lateral {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    ContinuousAt (idealEndpointLateral : Weight r n → Weight r r) X := by
  simpa only [idealEndpointLateral_eq_psdSquareRoot] using continuousAt_psdSquareRoot_gram hX

private theorem endpoint_lateral_posDef {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    (idealEndpointLateral X).PosDef := by
  rw [idealEndpointLateral_eq_psdSquareRoot]
  exact psdSquareRoot_posDef hX

private theorem continuousAt_endpoint_polar {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    ContinuousAt (fun Y : Weight r n => (idealEndpointLateral Y)⁻¹ * Y) X := by
  have hInv := (continuousAt_matrix_inverse_posDef (endpoint_lateral_posDef hX)).comp
    (continuousAt_endpoint_lateral hX)
  have hProd : Continuous (fun Y : Weight r r × Weight r n => Y.1 * Y.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hProd.continuousAt.comp (hInv.prodMk continuous_id.continuousAt)

private theorem continuousAt_endpoint_energy (A : Weight n n) {X : Weight r n}
    (hX : (X * Xᵀ).PosDef) : ContinuousAt (endpointEnergy A : Weight r n → ℝ) X := by
  have hQuad : Continuous (fun Y : Weight r n => Matrix.trace (Y * A⁻¹ * Yᵀ)) :=
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose).matrix_trace
  have hTrace : Continuous (Matrix.trace : Weight r r → ℝ) := continuous_id.matrix_trace
  exact (hQuad.continuousAt.const_mul (1 / 2 : ℝ)).sub
    (hTrace.continuousAt.comp (continuousAt_endpoint_lateral hX))

private theorem continuousAt_endpoint_residual_size (A : Weight n n) {X : Weight r n}
    (hX : (X * Xᵀ).PosDef) : ContinuousAt (endpointResidualSize A : Weight r n → ℝ) X := by
  have hLin : Continuous (fun Y : Weight r n => Y * A⁻¹) := continuous_id.matrix_mul continuous_const
  have hRes : ContinuousAt (endpointResidual A : Weight r n → Weight r n) X :=
    hLin.continuousAt.sub (continuousAt_endpoint_polar hX)
  have hSq : Continuous (fun Y : Weight r n => ∑ i, ∑ j, (Y i j) ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2
  exact (Real.continuous_sqrt.comp hSq).continuousAt.comp hRes

private theorem endpoint_polar_data {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    let N := idealEndpointLateral X
    let Q := N⁻¹ * X
    Q * Qᵀ = 1 ∧ X * Qᵀ = N ∧ X * (Qᵀ * Q) = X := by
  let N := idealEndpointLateral X
  let Q := N⁻¹ * X
  have hN := endpoint_lateral_posDef hX
  obtain ⟨hQQ, hXQ⟩ := polar_rectangular_gram hN X (endpoint_lateral_sq X).symm
  refine ⟨hQQ, hXQ, ?_⟩
  change X * (Qᵀ * Q) = X
  rw [← Matrix.mul_assoc X Qᵀ Q, hXQ]
  exact Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit

private theorem endpoint_energy_gap_near_critical {A : Weight n n} (hA : A.PosDef)
    {X₀ : Weight r n} (hX₀ : (X₀ * X₀ᵀ).PosDef) (hcrit : endpointResidualSize A X₀ = 0) :
    ∃ C : ℝ, ∀ᶠ X in 𝓝 X₀, (X * Xᵀ).PosDef →
      |endpointEnergy A X - endpointEnergy A X₀| ≤ C * endpointResidualSize A X ^ 2 := by
  let N (X : Weight r n) := idealEndpointLateral X
  let Q (X : Weight r n) := (N X)⁻¹ * X
  have hpol := endpoint_polar_data hX₀
  have hRes : endpointResidual A X₀ = 0 := endpoint_residual_eq_zero_of_size hcrit
  have hQeq : Q X₀ * A = X₀ := by
    rw [show Q X₀ = X₀ * A⁻¹ from (sub_eq_zero.mp hRes).symm,
      Matrix.nonsing_inv_mul_cancel_right A X₀ hA.det_pos.ne'.isUnit]
  have hInv : Q X₀ * A * (1 - (Q X₀)ᵀ * Q X₀) = 0 := by
    rw [hQeq, Matrix.mul_sub, Matrix.mul_one, hpol.2.2, sub_self]
  have hLevel : endpointEnergy A X₀ = -(1 / 2 : ℝ) * Matrix.trace (A * ((Q X₀)ᵀ * Q X₀)) := by
    rw [endpointEnergy, endpoint_potential_square hA _ _ hpol.2.1]
    change (1 / 2 : ℝ) * Matrix.trace (endpointResidual A X₀ * A * (endpointResidual A X₀)ᵀ) -
      (1 / 2 : ℝ) * Matrix.trace (A * ((Q X₀)ᵀ * Q X₀)) = _
    simp only [hRes, Matrix.zero_mul, Matrix.trace_zero, mul_zero, zero_sub, neg_mul]
  obtain ⟨C, _, hC⟩ := eventually_endpoint_energy_gap_le_residual hA hpol.1 hInv
  have hNear := (continuousAt_endpoint_polar hX₀).tendsto.eventually hC
  refine ⟨C, ?_⟩
  filter_upwards [hNear] with X hX hGram
  obtain ⟨hQQ, hXQ, hSupp⟩ := endpoint_polar_data hGram
  rw [endpoint_residual_size_sq, hLevel, neg_mul, sub_neg_eq_add]
  exact hX X (N X) hQQ hXQ hSupp

/-- The endpoint projected feedforward weight has a single full-row-rank critical limit. -/
theorem IsSolution.projected_endpoint_converges {κ : ℝ} (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse (1 / 2) M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ (X₀ : Weight r n) (N₀ : Weight r r), N₀.PosDef ∧ X₀ * A = N₀ * X₀ ∧
      X₀ * X₀ᵀ = N₀ * N₀ ∧ Tendsto (fun t => Vᵀ * W t) atTop (𝓝 X₀) := by
  obtain ⟨a, ha, hAlo⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  obtain ⟨R, hR, hAhi⟩ := fixed_matrix_entry_abs_bound A
  obtain ⟨c, hc, K, hKcomp, hKfloor, hKtail⟩ := h.exists_endpoint_slow_compact hA hK U V hV hKV hproj
  obtain ⟨B, hB, hDyn⟩ := h.eventually_endpointSlowDynamics hκ hA hK hdom U V hU hV hKV hproj
  let X (t : ℝ) := Vᵀ * W t
  let J (t : ℝ) := Vᵀ * rhsW A (W t) (M t)
  let H : Weight r n → ℝ := endpointEnergy A
  let g : Weight r n → ℝ := endpointResidualSize A
  let dH (t : ℝ) := Matrix.trace (endpointResidual A (X t) * (J t)ᵀ)
  let E (t : ℝ) := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) (idealEndpointLateral (X t))
  let L := 2 * (n : ℝ) * R + B
  let D := a * (((r : ℝ) * (n : ℝ) * B) / (2 * a)) ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ (t : ℝ) : J t = idealSlowFeedforward A (X t) (idealEndpointLateral (X t)) + E t := by
    simp only [J, rhsW, idealSlowFeedforward, E, slowFeedforwardError,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, X]
    module
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hKtail.and hDyn)
  let T := max 1 T₀
  have hTone : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hTK (t : ℝ) (ht : t ∈ Ici T) : X t ∈ K := (hT₀ t ((le_max_right _ _).trans ht)).1
  have hGram (x : Weight r n) (hx : x ∈ K) : (x * xᵀ).PosDef :=
    posDef_of_positive_matrix_floor (sq_pos_of_pos hc) (hKfloor x hx)
  have hDerEntries (t : ℝ) (ht : t ∈ Ici T) (i : Fin r) (j : Fin n) :
      HasDerivWithinAt (fun u => X u i j) (J t i j) (Ici 0) t := by
    rw [hJ]
    exact (hT₀ t ((le_max_right _ _).trans ht)).2.2.1 i j
  have hXder (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt X (J t) t := by
    have hw : HasDerivWithinAt X (J t) (Ici 0) t :=
      hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => hDerEntries t ht i j
    exact hw.hasDerivAt (Ici_mem_nhds (hTpos.trans_le ht))
  have hHder (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt (fun u => H (X u)) (dH t) t :=
    (hasDerivWithinAt_endpointEnergy hA (hGram _ (hTK t ht)) (hDerEntries t ht)).hasDerivAt
      (Ici_mem_nhds (hTpos.trans_le ht))
  have hE (t : ℝ) (ht : t ∈ Ici T) : ∀ i j, |E t i j| ≤ B * Real.exp (-t) :=
    (hT₀ t ((le_max_right _ _).trans ht)).2.2.2
  have hDiss (t : ℝ) (ht : t ∈ Ici T) :
      dH t ≤ -(a * (g (X t)) ^ 2) + D * Real.exp (-2 * t) := by
    change Matrix.trace (endpointResidual A (X t) * (J t)ᵀ) ≤ _
    rw [hJ]
    exact endpoint_perturbed_energy_bound hA ha hAlo (X t) (E t) (hE t ht)
  have hSpeed (t : ℝ) (ht : t ∈ Ici T) : ‖J t‖ ≤ L * (g (X t) + Real.exp (-t)) := by
    rw [hJ]
    exact endpoint_perturbed_speed_bound hA hR hB hAhi (X t) (E t) (hE t ht)
  have hHK : ContinuousOn H K := fun x hx =>
    (continuousAt_endpoint_energy A (hGram x hx)).continuousWithinAt
  have hgK : ContinuousOn g K := fun x hx =>
    (continuousAt_endpoint_residual_size A (hGram x hx)).continuousWithinAt
  obtain ⟨upper, hUpper⟩ := hKcomp.bddAbove_image hgK
  let speed := L * (max 0 upper + 1)
  have hSpeed' (t : ℝ) (ht : t ∈ Ici T) : ‖J t‖ ≤ speed := by
    apply (hSpeed t ht).trans
    apply mul_le_mul_of_nonneg_left _ hL
    exact add_le_add ((hUpper (mem_image_of_mem g (hTK t ht))).trans (le_max_right _ _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hTpos.le.trans ht)))
  have hLip : LipschitzOnWith ⟨speed, by dsimp [speed]; positivity⟩ X (Ici T) :=
    (convex_Ici _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hXder t ht).hasDerivWithinAt) (fun t ht => hSpeed' t ht)
  have hUC : UniformContinuousOn (fun t => g (X t)) (Ici T) := by
    rw [Metric.uniformContinuousOn_iff_le]
    intro ε hε
    obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKcomp.uniformContinuousOn_of_continuous hgK) ε hε
    obtain ⟨η, hη, hXη⟩ := Metric.uniformContinuousOn_iff_le.mp hLip.uniformContinuousOn δ hδ
    exact ⟨η, hη, fun t ht u hu htu => hgδ (X t) (hTK t ht) (X u) (hTK u hu) (hXη t ht u hu htu)⟩
  have hLocal (p : Weight r n) (hp : p ∈ K) (hpg : g p = 0) :
      ∃ C : ℝ, ∀ᶠ t in atTop ⊓ comap X (𝓝 p), |H (X t) - H p| ≤ C * (g (X t)) ^ 2 := by
    obtain ⟨C, hC⟩ := endpoint_energy_gap_near_critical hA (hGram p hp) hpg
    have hpX : Tendsto X (atTop ⊓ comap X (𝓝 p)) (𝓝 p) := tendsto_comap.mono_left inf_le_right
    refine ⟨C, ?_⟩
    filter_upwards [hpX.eventually hC, hKtail.filter_mono inf_le_left] with t hNear ht
    exact hNear (hGram (X t) ht)
  obtain ⟨_, ⟨X₀, hXlim⟩, hglim⟩ := finiteLength_of_compact_gradient hKcomp
    (x := X) (z := X) (dx := J) (H := H) (g := g) (b := 1)
    ha zero_lt_one hD hL hTK hHK hgK hUC (fun t _ => endpoint_residual_size_nonneg A (X t))
    hXder hHder (fun t ht => by simpa only [mul_one] using hDiss t ht)
    (fun t ht => by simpa only [neg_one_mul] using hSpeed t ht) hLocal
  have hX₀ : X₀ ∈ K := hKcomp.isClosed.mem_of_tendsto hXlim hKtail
  have hZero : g X₀ = 0 := tendsto_nhds_unique
    ((continuousAt_endpoint_residual_size A (hGram X₀ hX₀)).tendsto.comp hXlim) hglim
  obtain ⟨hN, hEq, hGram₀⟩ := endpoint_crit_equations hA (hGram X₀ hX₀) hZero
  exact ⟨X₀, idealEndpointLateral X₀, hN, hEq, hGram₀, hXlim⟩

/-- At `τ = 1/2` every original trajectory converges to an interior equilibrium
or its extended trajectory converges to a stationary point on the singular face. -/
theorem IsSolution.endpoint_limit_equilibrium_or_boundary {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) :
    (∃ p : State k n, IsEquilibrium (1 / 2) A p ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 p)) ∨
    ∃ p : ExtendedCoordinates k n, Tendsto (extendedTrajectory (1 / 2) C W M) atTop (𝓝 p) ∧
      p.2 = 0 ∧ (symOf p.1.2).PosSemidef ∧ symOf p.1.2 ≠ 0 ∧
      symOf p.1.2 * Matrix.of p.1.1 = 0 ∧ extendedField (2 * (1 / 2)) A p = 0 := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨K₀, hKpsd, hK, hDom⟩ := h.scaledInverse_tendsto hτ hA.posSemidef
  obtain ⟨r, d, U, V, κ, hκ, _, hV, _, hProj, hKV, hU⟩ := exists_kernel_range_frames hKpsd
  obtain ⟨X₀, N₀, hN, hEq, hGram, hXlim⟩ :=
    h.projected_endpoint_converges hκ hA hK hDom U V hU hV hKV hProj
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hM2 := h.projected_gram_limit_at_endpoint hAs V hGram hXlim
  rcases h.limit_equilibrium_or_boundary_of_projected_gram_limit hτ le_rfl hκ hA hC hCs
    hK hKpsd hDom U V hU hV hKV hProj hN hEq hGram hXlim hM2 with hInter | hBoundary
  · exact Or.inl ⟨(V * X₀, V * N₀ * Vᵀ), hInter⟩
  · exact Or.inr hBoundary

end HebbianPCA
