import HebbianPCA.LocalFlow
import HebbianPCA.WellPosed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening

/-! The original-time semiflow in independent coordinates and its null-set pullback. -/

open Filter Function Metric Set
open scoped Matrix NNReal Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- The admissible initial states in the product of the independent coordinates. -/
def admissibleCoordinates (k n : ℕ) : Set (InitialCoordinates k n) :=
  {x | (symOf x.2).PosDef}

/-- Encode the two weight matrices using the independent upper-triangular entries of `M`. -/
def encodeWeights (W : Weight k n) (M : Weight k k) : InitialCoordinates k n :=
  (fun i j => W i j, fun ij => M ij.1.1 ij.1.2)

private theorem encoded_initial {x : InitialCoordinates k n} {W : Weight k n} {M : Weight k k}
    (hW : W = Matrix.of x.1) (hM : M = symOf x.2) : encodeWeights W M = x := by
  subst W
  subst M
  apply Prod.ext
  · rfl
  · funext ij
    exact dif_pos ij.2

private theorem derivative_encoded_weights {τ : ℝ} {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => encodeWeights (W u) (M u))
      (coordinateField τ A (encodeWeights (W t) (M t))) (Ici 0) t := by
  let x (u : ℝ) := encodeWeights (W u) (M u)
  have hDecode (u : ℝ) (hu : 0 ≤ u) : symOf (x u).2 = M u :=
    symOf_restrict_upper (by simpa using (h u hu).1.isHermitian.eq)
  obtain ⟨_, hW', hM'⟩ := h t ht
  apply (hasDerivWithinAt_coordinateField_iff τ hA x (Ici 0) t).mpr
  refine ⟨?_, ?_⟩
  · intro i j
    rw [hDecode t ht]
    exact hW' i j
  · intro i j
    rw [hDecode t ht]
    exact (hM' i j).congr_of_mem (fun u hu =>
      congrArg (fun P : Weight k k => P i j) (hDecode u hu)) ht

private theorem exists_coordinate_curve {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) (x : InitialCoordinates k n) (hx : x ∈ admissibleCoordinates k n) :
    ∃ X : ℝ → InitialCoordinates k n, X 0 = x ∧ ∀ t ∈ Ici (0 : ℝ),
      X t ∈ admissibleCoordinates k n ∧
        HasDerivWithinAt X (coordinateField τ A (X t)) (Ici 0) t := by
  obtain ⟨W, M, hS, hW, hM, _⟩ := globalExistenceAndUniqueness hτ hA k x hx
  refine ⟨fun t => encodeWeights (W t) (M t), encoded_initial hW hM, fun t ht => ⟨?_, ?_⟩⟩
  · change (symOf (fun ij => M t ij.1.1 ij.1.2)).PosDef
    rw [symOf_restrict_upper (by simpa using (hS t ht).1.isHermitian.eq)]
    exact (hS t ht).1
  · exact derivative_encoded_weights (by simpa using hA.isHermitian.eq) hS ht

/-- The original-time flow in the independent coordinates. Its extension outside the admissible
initial states is the constant curve. -/
noncomputable def synapticFlow {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    (x : InitialCoordinates k n) : ℝ → InitialCoordinates k n := by
  classical
  exact if hx : x ∈ admissibleCoordinates k n then (exists_coordinate_curve hτ hA x hx).choose
    else fun _ => x

theorem synapticFlow_zero {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    (x : InitialCoordinates k n) : synapticFlow hτ hA x 0 = x := by
  classical
  by_cases hx : x ∈ admissibleCoordinates k n
  · simpa only [synapticFlow, dif_pos hx] using (exists_coordinate_curve hτ hA x hx).choose_spec.1
  · simp only [synapticFlow, dif_neg hx]

theorem synapticFlow_solves {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    {x : InitialCoordinates k n} (hx : x ∈ admissibleCoordinates k n) {t : ℝ} (ht : 0 ≤ t) :
    synapticFlow hτ hA x t ∈ admissibleCoordinates k n ∧
      HasDerivWithinAt (synapticFlow hτ hA x) (coordinateField τ A (synapticFlow hτ hA x t)) (Ici 0) t := by
  classical
  simpa only [synapticFlow, dif_pos hx] using (exists_coordinate_curve hτ hA x hx).choose_spec.2 t ht

/-- Sampling the selected solution after an elapsed time agrees with restarting at that state. -/
theorem synapticFlow_add {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    {x : InitialCoordinates k n} (hx : x ∈ admissibleCoordinates k n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    synapticFlow hτ hA x (s + t) = synapticFlow hτ hA (synapticFlow hτ hA x s) t := by
  let y := synapticFlow hτ hA x s
  have hy : y ∈ admissibleCoordinates k n := (synapticFlow_solves hτ hA hx hs).1
  have hY : CoordinateSolutionOn τ A (synapticFlow hτ hA y) 0 t := fun u hu =>
    (synapticFlow_solves hτ hA hy hu.1).2.mono Icc_subset_Ici_self
  let shift (u : ℝ) := s + u
  have hShift : MapsTo shift (Icc 0 t) (Ici 0) := fun u hu => add_nonneg hs hu.1
  have hX : CoordinateSolutionOn τ A (synapticFlow hτ hA x ∘ shift) 0 t := by
    intro u hu
    have hAffine : HasDerivWithinAt shift (1 : ℝ) (Icc 0 t) u :=
      ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    simpa only [one_smul] using
      ((synapticFlow_solves hτ hA hx (hShift hu)).2.scomp u hAffine hShift)
  have hEq := hY.eqOn hτ hA ht hX (by simp only [synapticFlow_zero, comp_apply, shift, add_zero]; rfl)
    (by simpa only [synapticFlow_zero] using hy)
  exact (hEq ⟨ht, le_rfl⟩).symm

theorem synapticFlow_iterate {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosSemidef)
    {x : InitialCoordinates k n} (hx : x ∈ admissibleCoordinates k n) {T : ℝ} (hT : 0 ≤ T)
    (j : ℕ) : (fun y => synapticFlow hτ hA y T)^[j] x = synapticFlow hτ hA x ((j : ℝ) * T) := by
  induction j with
  | zero => simp only [iterate_zero, id_eq, Nat.cast_zero, zero_mul, synapticFlow_zero]
  | succ j ih =>
    rw [iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul]
    exact (synapticFlow_add hτ hA hx (mul_nonneg (Nat.cast_nonneg _) hT) hT).symm

/-- Every original solution with the given initial condition has the coordinates of the semiflow. -/
theorem IsSolution.encode_eq_synapticFlow {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k} (hS : IsSolution τ A W M)
    {x : InitialCoordinates k n} (hW : W 0 = Matrix.of x.1) (hM : M 0 = symOf x.2)
    {t : ℝ} (ht : 0 ≤ t) : encodeWeights (W t) (M t) = synapticFlow hτ hA x t := by
  have hx : x ∈ admissibleCoordinates k n := by
    change (symOf x.2).PosDef
    rw [← hM]
    exact (hS 0 left_mem_Ici).1
  have hX : CoordinateSolutionOn τ A (fun u => encodeWeights (W u) (M u)) 0 t := fun u hu =>
    (derivative_encoded_weights (by simpa using hA.isHermitian.eq) hS hu.1).mono Icc_subset_Ici_self
  have hY : CoordinateSolutionOn τ A (synapticFlow hτ hA x) 0 t := fun u hu =>
    (synapticFlow_solves hτ hA hx hu.1).2.mono Icc_subset_Ici_self
  have hEq := hY.eqOn hτ hA ht hX ((synapticFlow_zero hτ hA x).trans (encoded_initial hW hM).symm)
    (by simpa only [synapticFlow_zero] using hx)
  exact (hEq ⟨ht, le_rfl⟩).symm

section FiniteTimeDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem reverse_distance_bound {f : E → E} {K : ℝ≥0} {B : ℝ → Set E}
    {x y : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzOnWith K f (B t))
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hXB : ∀ t ∈ Icc 0 T, x t ∈ B t) (hYB : ∀ t ∈ Icc 0 T, y t ∈ B t) :
    dist (x 0) (y 0) ≤ dist (x T) (y T) * Real.exp ((K : ℝ) * T) := by
  let reverseTime (u : ℝ) := T - u
  have hRev : MapsTo reverseTime (Icc 0 T) (Icc 0 T) := fun u hu =>
    ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  have hDeriv (z : ℝ → E) (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (f (z t)) (Icc 0 T) t)
      (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt (z ∘ reverseTime)
        (-f (z (reverseTime u))) (Ici u) u := by
    have hAffine : HasDerivWithinAt reverseTime (-1 : ℝ) (Icc 0 T) u :=
      ((hasDerivAt_id u).const_sub T).hasDerivWithinAt
    have hD := (hZ _ (hRev ⟨hu.1, hu.2.le⟩)).scomp u hAffine hRev
    have hOn : Icc (0 : ℝ) T ∈ 𝓝[Ici u] u :=
      mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hu.2, fun _ hw => ⟨hu.1.trans hw.2, hw.1.le⟩⟩
    simpa only [neg_one_smul] using hD.mono_of_mem_nhdsWithin hOn
  have hCont (z : ℝ → E) (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (f (z t)) (Icc 0 T) t) :
      ContinuousOn (z ∘ reverseTime) (Icc 0 T) :=
    (show ContinuousOn z (Icc 0 T) from fun u hu => (hZ u hu).continuousWithinAt).comp
      (continuous_const.sub continuous_id).continuousOn hRev
  have hNeg (u : ℝ) (hu : u ∈ Ico 0 T) :
      LipschitzOnWith K (fun z => -f z) (B (reverseTime u)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [dist_neg_neg] using (hLip _ (hRev ⟨hu.1, hu.2.le⟩)).dist_le_mul v hv w hw
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => -f z) (s := fun u => B (reverseTime u))
    hNeg (hCont x hX) (hDeriv x hX) (fun u hu => hXB _ (hRev ⟨hu.1, hu.2.le⟩))
    (hCont y hY) (hDeriv y hY) (fun u hu => hYB _ (hRev ⟨hu.1, hu.2.le⟩))
    (le_refl _) T ⟨hT, le_rfl⟩
  simpa only [comp_apply, reverseTime, sub_self, sub_zero] using h

/-- Complete forward trajectories in an open smooth region have locally bi-Lipschitz time maps
on every fixed finite interval. The initial points may be restricted to an arbitrary subset. -/
theorem finite_time_flow_dist_bounds_near [ProperSpace E] {f : E → E} {s U : Set E}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {X : E → ℝ → E} {T : ℝ}
    (h0 : ∀ x ∈ s, X x 0 = x) (hX : ∀ x ∈ s, ∀ t ∈ Icc 0 T,
      X x t ∈ U ∧ HasDerivWithinAt (X x) (f (X x t)) (Icc 0 T) t)
    {p : E} (hp : p ∈ s) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0,
      ∀ t ∈ Icc 0 T, ∀ x ∈ ball p δ ∩ s, ∀ y ∈ ball p δ ∩ s,
        dist (X x t) (X y t) ≤ (C : ℝ) * dist x y ∧
        dist x y ≤ (C : ℝ) * dist (X x t) (X y t) := by
  have hCont (x : E) (hx : x ∈ s) : ContinuousOn (X x) (Icc 0 T) :=
    fun u hu => (hX x hx u hu).2.continuousWithinAt
  have hRight (x : E) (hx : x ∈ s) (u : ℝ) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt (X x) (f (X x u)) (Ici u) u := by
    apply (hX x hx u ⟨hu.1, hu.2.le⟩).2.mono_of_mem_nhdsWithin
    exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hu.2, fun _ hz => ⟨hu.1.trans hz.2, hz.1.le⟩⟩
  let K := X p '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hCont p hp)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hX p hp t ht).1
  obtain ⟨r, hr, hTh⟩ := hK.exists_cthickening_subset_open hU hKU
  have hSmooth : ContDiffOn ℝ 1 f U := fun z hz => (hf z hz).contDiffWithinAt
  obtain ⟨L, hL⟩ := hK.cthickening.bddAbove_image
    ((hSmooth.continuousOn_fderiv_of_isOpen hU le_rfl).mono hTh).nnnorm
  let B (t : ℝ) := closedBall (X p t) r
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzOnWith L f (B t) := by
    have hB : B t ⊆ cthickening r K :=
      closedBall_subset_cthickening (show X p t ∈ K from ⟨t, ht, rfl⟩) r
    exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hf z (hTh (hB hz))).differentiableAt le_rfl)
      (fun z hz => hL (mem_image_of_mem _ (hB hz))) (convex_closedBall _ _)
  let C := Real.exp ((L : ℝ) * T)
  have hC : 0 < C := Real.exp_pos _
  let δ := r / (2 * C)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hExp (t : ℝ) (ht : t ≤ T) : Real.exp ((L : ℝ) * t) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
  have hTrap (x : E) (hx : x ∈ ball p δ ∩ s) (t : ℝ) (ht : t ∈ Icc 0 T) : X x t ∈ B t := by
    let error (u : ℝ) := dist (X x u) (X p u)
    let exit := Icc 0 T ∩ error ⁻¹' Ici r
    have hError : ContinuousOn error (Icc 0 T) :=
      continuous_dist.comp_continuousOn ((hCont x hx.2).prodMk (hCont p hp))
    have hExit : IsCompact exit := isCompact_Icc.of_isClosed_subset
      (hError.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have hNoExit : ¬ exit.Nonempty := by
      intro hNonempty
      obtain ⟨b, hb⟩ := hExit.exists_isLeast hNonempty
      have hbT : b ∈ Icc 0 T := hb.1.1
      have hBefore (u : ℝ) (hu : u ∈ Ico 0 b) : X x u ∈ B u := by
        change error u ≤ r
        have hLt : error u < r := lt_of_not_ge fun hw => not_le_of_gt hu.2
          (hb.2 (show u ∈ exit from ⟨⟨hu.1, hu.2.le.trans hbT.2⟩, hw⟩))
        exact hLt.le
      have hInit : dist (X x 0) (X p 0) ≤ dist x p := by rw [h0 x hx.2, h0 p hp]
      have hSmall := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := B)
        (fun u hu => hLip u ⟨hu.1, hu.2.le.trans hbT.2⟩)
        ((hCont x hx.2).mono (Icc_subset_Icc_right hbT.2))
        (fun u hu => hRight x hx.2 u ⟨hu.1, hu.2.trans_le hbT.2⟩) hBefore
        ((hCont p hp).mono (Icc_subset_Icc_right hbT.2))
        (fun u hu => hRight p hp u ⟨hu.1, hu.2.trans_le hbT.2⟩)
        (fun _ _ => mem_closedBall_self hr.le) hInit b ⟨hbT.1, le_rfl⟩
      have hbsmall : error b < r := by
        calc
          error b ≤ dist x p * Real.exp ((L : ℝ) * (b - 0)) := hSmall
          _ ≤ dist x p * C := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left (hExp b hbT.2) dist_nonneg
          _ < δ * C := mul_lt_mul_of_pos_right hx.1 hC
          _ = r / 2 := by dsimp only [δ]; field_simp; ring
          _ < r := half_lt_self hr
      exact (not_le_of_gt hbsmall) hb.1.2
    have hErrorLt : error t < r :=
      lt_of_not_ge fun h => hNoExit ⟨t, ht, h⟩
    exact hErrorLt.le
  refine ⟨δ, hδ, ⟨C, hC.le⟩, fun t ht x hx y hy => ⟨?_, ?_⟩⟩
  · have hInit : dist (X x 0) (X y 0) ≤ dist x y := by rw [h0 x hx.2, h0 y hy.2]
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := B)
      (fun u hu => hLip u ⟨hu.1, hu.2.le.trans ht.2⟩)
      ((hCont x hx.2).mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hRight x hx.2 u ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu => hTrap x hx u ⟨hu.1, hu.2.le.trans ht.2⟩)
      ((hCont y hy.2).mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hRight y hy.2 u ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu => hTrap y hy u ⟨hu.1, hu.2.le.trans ht.2⟩) hInit t ⟨ht.1, le_rfl⟩
    change dist (X x t) (X y t) ≤ C * dist x y
    rw [sub_zero] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hExp t ht.2) dist_nonneg)
  · have h := reverse_distance_bound (B := B) ht.1
      (fun u hu => hLip u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu => (hX x hx.2 u ⟨hu.1, hu.2.trans ht.2⟩).2.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => (hX y hy.2 u ⟨hu.1, hu.2.trans ht.2⟩).2.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hTrap x hx u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu => hTrap y hy u ⟨hu.1, hu.2.trans ht.2⟩)
    rw [h0 x hx.2, h0 y hy.2] at h
    change dist x y ≤ C * dist (X x t) (X y t)
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hExp t ht.2) dist_nonneg)

/-- At a stationary trajectory, the prescribed finite time map of a solution family has
strict derivative given by the exponential of the field derivative. -/
theorem finite_time_family_timeMap_hasStrictFDerivAt [ProperSpace E] [CompleteSpace E]
    {f : E → E} {s U : Set E} (hs : IsOpen s) (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {X : E → ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ x, X x 0 = x) (hX : ∀ x ∈ s, ∀ t ∈ Icc 0 T,
      X x t ∈ U ∧ HasDerivWithinAt (X x) (f (X x t)) (Icc 0 T) t)
    {p : E} (hp : p ∈ s) (hStationary : ∀ t ∈ Icc 0 T, X p t = p)
    {D : E →L[ℝ] E} (hJ : HasStrictFDerivAt f D p) :
    HasStrictFDerivAt (fun x => X x T) (NormedSpace.exp ℝ (T • D)) p := by
  obtain ⟨δ, hδ, C, hB⟩ := finite_time_flow_dist_bounds_near hU hf (fun x _ => h0 x) hX hp
  let Y (x : E) (t : ℝ) := X x (projIcc 0 T hT t)
  have hYeq (x : E) : EqOn (Y x) (X x) (Icc 0 T) := by
    intro t ht
    simp only [Y, projIcc_of_mem hT ht]
  have hYCont (x : E) (hx : x ∈ s) : Continuous (Y x) := by
    have hCont : ContinuousOn (X x) (Icc 0 T) := fun u hu => (hX x hx u hu).2.continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.mp hCont).comp continuous_projIcc
  have hProd : ContinuousOn (fun w : E × ℝ => Y w.1 w.2) ((ball p δ ∩ s) ×ˢ (univ : Set ℝ)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
      (fun x hx => (hYCont x hx.2).continuousOn)
      (fun t _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
        (hB (projIcc 0 T hT t) (projIcc 0 T hT t).2 x hx y hy).1)
  have hJoint (t : ℝ) : ContinuousAt (fun w : E × ℝ => Y w.1 w.2) (p, t) :=
    hProd.continuousAt (((isOpen_ball.inter hs).prod isOpen_univ).mem_nhds ⟨⟨mem_ball_self hδ, hp⟩, trivial⟩)
  have hMap : (fun x => Y x T) = fun x => X x T := funext fun x => hYeq x ⟨hT, le_rfl⟩
  rw [← hMap]
  apply timeMap_derivative_eq_exp hT hJ Y (fun x => (hYeq x ⟨le_rfl, hT⟩).trans (h0 x))
    (fun t ht => (hYeq p ht).trans (hStationary t ht)) (fun t _ => hJoint t)
  filter_upwards [hs.mem_nhds hp] with x hx
  refine ⟨(hYCont x hx).continuousOn, fun t ht => ?_⟩
  have hmem : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  rw [hYeq x hmem]
  apply ((hX x hx t hmem).2.congr_of_mem (fun _ hu => hYeq x hu) hmem).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun _ hu => ⟨ht.1.trans hu.2, hu.1.le⟩⟩

end FiniteTimeDependence

private theorem continuous_coordinate_lateral_matrix (k n : ℕ) :
    Continuous (fun x : InitialCoordinates k n => symOf x.2) := by
  apply continuous_matrix
  intro i j
  by_cases h : i ≤ j
  · simpa only [symOf, Matrix.of_apply, dif_pos h] using
      (continuous_apply (⟨(i, j), h⟩ : UpperTriangular k)).comp
        (continuous_snd : Continuous (Prod.snd : InitialCoordinates k n → UpperTriangular k → ℝ))
  · simpa only [symOf, Matrix.of_apply, dif_neg h] using
      (continuous_apply (⟨(j, i), le_of_not_ge h⟩ : UpperTriangular k)).comp
        (continuous_snd : Continuous (Prod.snd : InitialCoordinates k n → UpperTriangular k → ℝ))

/-- Strict positivity is open in the independent symmetric coordinates. -/
theorem isOpen_admissibleCoordinates (k n : ℕ) : IsOpen (admissibleCoordinates k n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hPos : (symOf p.2).PosDef := hp
  let q (w : InitialCoordinates k n × (Fin k → ℝ)) :=
    dotProduct (star w.2) (symOf w.1.2 *ᵥ w.2)
  have hq : Continuous q := by
    dsimp only [q]
    simp only [star_trivial]
    exact continuous_snd.matrix_dotProduct
      (((continuous_coordinate_lateral_matrix k n).comp continuous_fst).matrix_mulVec continuous_snd)
  have hPositive : ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : Fin k → ℝ) 1, 0 < q (x, v) :=
    (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
      (P := fun x v => 0 < q (x, v)) fun v hv => by
        have hNe : v ≠ 0 := by
          intro he
          simp only [he, mem_sphere_zero_iff_norm, norm_zero, zero_ne_one] at hv
        exact hq.continuousAt (Ioi_mem_nhds (hPos.2 v hNe))
  filter_upwards [hPositive] with x hx
  change (symOf x.2).PosDef
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (symOf_isSymm x.2).eq
  · intro v hv
    let a := ‖v‖⁻¹
    let z := a • v
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hz : z ∈ sphere (0 : Fin k → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    have h := hx z hz
    simp only [q, z, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at h
    have hPositiveVec := (mul_pos_iff_of_pos_left ha).mp ((mul_pos_iff_of_pos_left ha).mp h)
    simpa only [star_trivial] using hPositiveVec

private def nonsingularCoordinates (k n : ℕ) : Set (InitialCoordinates k n) :=
  {x | (symOf x.2).det ≠ 0}

private theorem isOpen_nonsingularCoordinates (k n : ℕ) : IsOpen (nonsingularCoordinates k n) :=
  isOpen_ne_fun (continuous_coordinate_lateral_matrix k n).matrix_det continuous_const

theorem synapticFlow_dist_bounds_near {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {p : InitialCoordinates k n} (hp : p ∈ admissibleCoordinates k n)
    (T : ℝ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T,
      ∀ x ∈ ball p δ ∩ admissibleCoordinates k n, ∀ y ∈ ball p δ ∩ admissibleCoordinates k n,
        dist (synapticFlow hτ hA x t) (synapticFlow hτ hA y t) ≤ (C : ℝ) * dist x y ∧
        dist x y ≤ (C : ℝ) * dist (synapticFlow hτ hA x t) (synapticFlow hτ hA y t) := by
  apply finite_time_flow_dist_bounds_near (f := coordinateField τ A) (isOpen_nonsingularCoordinates k n)
    (fun x hx => contDiffAt_coordinateField τ A x hx) (fun x _ => synapticFlow_zero hτ hA x) ?_ hp
  intro x hx t ht
  obtain ⟨hM, hD⟩ := synapticFlow_solves hτ hA hx ht.1
  exact ⟨(show (symOf (synapticFlow hτ hA x t).2).PosDef from hM).det_pos.ne',
    hD.mono Icc_subset_Ici_self⟩

/-- An equilibrium in the admissible coordinates is stationary for the global semiflow. -/
theorem synapticFlow_stationary {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {p : InitialCoordinates k n} (hp : p ∈ admissibleCoordinates k n)
    (hzero : coordinateField τ A p = 0) {t : ℝ} (ht : 0 ≤ t) : synapticFlow hτ hA p t = p := by
  have hX : CoordinateSolutionOn τ A (synapticFlow hτ hA p) 0 t := fun u hu =>
    (synapticFlow_solves hτ hA hp hu.1).2.mono Icc_subset_Ici_self
  have hConst : CoordinateSolutionOn τ A (fun _ => p) 0 t := fun u _ => by
    simpa only [hzero] using hasDerivWithinAt_const u (Icc 0 t) p
  have hEq := hX.eqOn hτ hA ht hConst (synapticFlow_zero hτ hA p)
    (by simpa only [synapticFlow_zero] using hp)
  exact hEq ⟨ht, le_rfl⟩

/-- Strict differentiation of the actual original-time map, at any fixed nonnegative time. -/
theorem synapticFlow_timeMap_hasStrictFDerivAt {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {p : InitialCoordinates k n} (hp : p ∈ admissibleCoordinates k n)
    (hzero : coordinateField τ A p = 0) {T : ℝ} (hT : 0 ≤ T) :
    HasStrictFDerivAt (fun x => synapticFlow hτ hA x T)
      (NormedSpace.exp ℝ (T • fderiv ℝ (coordinateField τ A) p)) p := by
  have hPos : (symOf p.2).PosDef := hp
  apply finite_time_family_timeMap_hasStrictFDerivAt (isOpen_admissibleCoordinates k n)
    (isOpen_nonsingularCoordinates k n) (fun x hx => contDiffAt_coordinateField τ A x hx) hT
    (synapticFlow_zero hτ hA) ?_ hp (fun t ht => synapticFlow_stationary hτ hA hp hzero ht.1)
    ((contDiffAt_coordinateField τ A p hPos.det_pos.ne').hasStrictFDerivAt le_rfl)
  intro x hx t ht
  obtain ⟨hM, hD⟩ := synapticFlow_solves hτ hA hx ht.1
  exact ⟨(show (symOf (synapticFlow hτ hA x t).2).PosDef from hM).det_pos.ne',
    hD.mono Icc_subset_Ici_self⟩

theorem synapticFlow_continuousOn {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun x => synapticFlow hτ hA x T) (admissibleCoordinates k n) := by
  intro p hp
  obtain ⟨δ, hδ, C, hB⟩ := synapticFlow_dist_bounds_near hτ hA hp T
  have hLip : LipschitzOnWith C (fun x => synapticFlow hτ hA x T)
      (ball p δ ∩ admissibleCoordinates k n) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => (hB T ⟨hT, le_rfl⟩ x hx y hy).1
  exact (hLip.continuousOn p ⟨mem_ball_self hδ, hp⟩).mono_of_mem_nhdsWithin <|
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)) self_mem_nhdsWithin

open MeasureTheory in
theorem synapticFlow_measurable {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun x : InitialCoordinates k n => synapticFlow hτ hA x T) := by
  apply measurable_of_restrict_of_restrict_compl (isOpen_admissibleCoordinates k n).measurableSet
  · exact (continuousOn_iff_continuous_restrict.mp (synapticFlow_continuousOn hτ hA hT)).measurable
  · have h : (admissibleCoordinates k n)ᶜ.restrict (fun x => synapticFlow hτ hA x T) = Subtype.val := by
      funext x
      change synapticFlow hτ hA x.1 T = x.1
      have hx : x.1 ∉ admissibleCoordinates k n := x.2
      simp only [synapticFlow, dif_neg hx]
    rw [h]
    exact measurable_subtype_coe

open MeasureTheory in
/-- At each nonnegative time, the preimage of a Lebesgue-null set is null among the admissible
initial states. The measure is in the independent matrix coordinates. -/
theorem synapticFlow_null_preimage {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {T : ℝ} (hT : 0 ≤ T) {Z : Set (InitialCoordinates k n)}
    (hZ : volume Z = 0) :
    volume (admissibleCoordinates k n ∩ (fun x => synapticFlow hτ hA x T) ⁻¹' Z) = 0 := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  apply null_preimage_on_of_locally_dist_le volume volume rfl ?_ hZ
  intro p hp
  obtain ⟨δ, hδ, C, hB⟩ := synapticFlow_dist_bounds_near hτ hA hp T
  exact ⟨ball p δ, isOpen_ball, mem_ball_self hδ, C, fun x hx y hy =>
    (hB T ⟨hT, le_rfl⟩ x hx y hy).2⟩

open MeasureTheory in
/-- The total time map preserves null preimages. It acts as the identity off the admissible set. -/
theorem synapticFlow_preimage_null {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {T : ℝ} (hT : 0 ≤ T) {Z : Set (InitialCoordinates k n)}
    (hZ : volume Z = 0) : volume ((fun x => synapticFlow hτ hA x T) ⁻¹' Z) = 0 := by
  classical
  apply measure_mono_null (t := (admissibleCoordinates k n ∩ (fun x => synapticFlow hτ hA x T) ⁻¹' Z) ∪ Z)
  · intro x hx
    by_cases h : x ∈ admissibleCoordinates k n
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (by simpa only [mem_preimage, synapticFlow, dif_neg h] using hx)
  · exact measure_union_null (synapticFlow_null_preimage hτ hA hT hZ) hZ

end HebbianPCA
