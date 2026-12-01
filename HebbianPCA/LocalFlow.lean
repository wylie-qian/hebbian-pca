import HebbianPCA.FlowLinearization
import HebbianPCA.NullPullback
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local solution families for autonomous vector fields and their time maps. -/

open Filter Function Metric Set
open scoped NNReal Topology

namespace HebbianPCA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common forward solution interval on a ball of initial points. The curves are extended by
their endpoint values outside that interval. `region` bounds the states reached on the interval. -/
structure LocalFlowSegment (f : E → E) (p : E) where
  duration : ℝ
  duration_pos : 0 < duration
  radius : ℝ
  radius_pos : 0 < radius
  region : Set E
  fieldConstant : ℝ≥0
  field_lipschitz : LipschitzOnWith fieldConstant f region
  seed_subset : ball p radius ⊆ region
  curve : E → ℝ → E
  initial : ∀ x, curve x 0 = x
  derivative : ∀ x ∈ ball p radius, ∀ t ∈ Icc 0 duration,
    HasDerivWithinAt (curve x) (f (curve x t)) (Icc 0 duration) t
  stays_in : ∀ x ∈ ball p radius, ∀ t, curve x t ∈ region
  extend_time : ∀ x ∈ ball p radius, ∀ t,
    curve x (projIcc 0 duration duration_pos.le t) = curve x t

private theorem exists_bounded_picard_solution [CompleteSpace E] {f : E → E} {x : E}
    {T R C : ℝ} {K : ℝ≥0}
    (h : IsPicardLindelof (fun _ => f) 0 0 T x K R C) :
    ∃ y : ℝ → E, y 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) ∧
      (∀ t, y t ∈ closedBall x R) ∧ ∀ t, y (projIcc 0 T h.ht₀.2 t) = y t := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h.norm_le₀
  let v : PicardLindelof E :=
    { toFun := fun _ => f
      tMin := 0
      tMax := T
      t₀ := ⟨0, h.ht₀⟩
      x₀ := x
      C := ⟨C, hC⟩
      R := ⟨R, h.hR⟩
      L := K
      isPicardLindelof := h }
  obtain ⟨g, hg⟩ := v.exists_fixed
  refine ⟨fun t => g (v.proj t), ?_, ?_, ?_, ?_⟩
  · have h0 : v.proj 0 = v.t₀ := v.proj_coe v.t₀
    change g (v.proj 0) = x
    rw [h0]
    exact g.map_t₀
  · intro t ht
    let u : Icc v.tMin v.tMax := ⟨t, ht⟩
    change HasDerivWithinAt (g ∘ v.proj) (v u (g (v.proj u))) (Icc v.tMin v.tMax) u
    simpa only [hg, v.proj_coe] using g.hasDerivWithinAt_next u
  · exact fun t => g.mem_closedBall (v.proj t)
  · intro t
    change g (v.proj (v.proj t)) = g (v.proj t)
    rw [v.proj_coe]

/-- A continuously differentiable autonomous vector field has a local flow segment near
each point. The time interval is uniform for the entire ball of nearby initial conditions. -/
theorem exists_localFlowSegment [CompleteSpace E] {f : E → E} {p : E}
    (hf : ContDiffAt ℝ 1 f p) : Nonempty (LocalFlowSegment f p) := by
  classical
  obtain ⟨K, U, hU, hKLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let R := δ / 4
  have hR : 0 < R := by positivity
  let B := closedBall p (2 * R)
  have hBU : B ⊆ U := (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hδU
  have hBLip : LipschitzOnWith K f B := hKLip.mono hBU
  have hp : p ∈ B := mem_closedBall_self (by positivity)
  let C := 1 + ‖f p‖ + (K : ℝ) * (2 * R)
  have hC : 0 < C := by dsimp only [C]; positivity
  let T := R / C
  have hT : 0 < T := div_pos hR hC
  have hNorm (x : E) (hx : x ∈ B) : ‖f x‖ ≤ C := by
    have hD := (hBLip.dist_le_mul x hx p hp).trans
      (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    rw [dist_eq_norm] at hD
    have hTriangle := norm_sub_norm_le (f x) (f p)
    dsimp only [C]
    linarith only [hD, hTriangle]
  have hBall (x : E) (hx : x ∈ ball p R) : closedBall x R ⊆ B := by
    intro z hz
    change dist z p ≤ 2 * R
    exact (dist_triangle z x p).trans (by simpa only [two_mul] using add_le_add hz hx.le)
  have hPic (x : E) (hx : x ∈ ball p R) : IsPicardLindelof (fun _ => f) 0 0 T x K R C :=
    { ht₀ := ⟨le_rfl, hT.le⟩
      hR := hR.le
      lipschitz := fun _ _ => hBLip.mono (hBall x hx)
      cont := fun _ _ => continuousOn_const
      norm_le := fun _ _ z hz => hNorm z (hBall x hx hz)
      C_mul_le_R := by
        rw [sub_zero, sub_self, max_eq_left hT.le]
        dsimp only [T]
        have hEq : C * (R / C) = R := by field_simp
        rw [hEq] }
  choose Y hInit hDeriv hIn hExt using
    fun x : ball p R => exists_bounded_picard_solution (hPic x x.2)
  let X (x : E) (t : ℝ) := if hx : x ∈ ball p R then Y ⟨x, hx⟩ t else x
  refine ⟨{ duration := T
            duration_pos := hT
            radius := R
            radius_pos := hR
            region := B
            fieldConstant := K
            field_lipschitz := hBLip
            seed_subset := fun x hx => by
              change dist x p ≤ 2 * R
              exact hx.le.trans (by linarith only [hR])
            curve := X
            initial := ?_
            derivative := ?_
            stays_in := ?_
            extend_time := ?_ }⟩
  · intro x
    by_cases hx : x ∈ ball p R
    · simpa only [X, dif_pos hx] using hInit ⟨x, hx⟩
    · simp only [X, dif_neg hx]
  · intro x hx t ht
    simpa only [X, dif_pos hx] using hDeriv ⟨x, hx⟩ t ht
  · intro x hx t
    exact hBall x hx (by simpa only [X, dif_pos hx] using hIn ⟨x, hx⟩ t)
  · intro x hx t
    simpa only [X, dif_pos hx] using hExt ⟨x, hx⟩ t

namespace LocalFlowSegment

variable {f : E → E} {p : E} (S : LocalFlowSegment f p)

private theorem right_derivative_of_closed_interval {g : ℝ → E} {g' : E} {a b t : ℝ}
    (ht : t ∈ Ico a b) (h : HasDerivWithinAt g g' (Icc a b) t) :
    HasDerivWithinAt g g' (Ici t) t :=
  h.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Iio b, isOpen_Iio, ht.2, fun _ hu => ⟨ht.1.trans hu.2, hu.1.le⟩⟩

theorem right_derivative {x : E} (hx : x ∈ ball p S.radius) {t : ℝ}
    (ht : t ∈ Ico 0 S.duration) :
    HasDerivWithinAt (S.curve x) (f (S.curve x t)) (Ici t) t :=
  right_derivative_of_closed_interval ht (S.derivative x hx t ⟨ht.1, ht.2.le⟩)

theorem continuous_curve {x : E} (hx : x ∈ ball p S.radius) : Continuous (S.curve x) := by
  have hc : ContinuousOn (S.curve x) (Icc 0 S.duration) :=
    fun t ht => (S.derivative x hx t ht).continuousWithinAt
  have hProjected := (continuousOn_iff_continuous_restrict.mp hc).comp
    (continuous_projIcc (h := S.duration_pos.le) : Continuous (projIcc 0 S.duration S.duration_pos.le))
  convert hProjected using 1
  funext t
  exact (S.extend_time x hx t).symm

/-- The local solutions agree with any other segment lying in the common Lipschitz region. -/
theorem agrees_on {x : E} (hx : x ∈ ball p S.radius) {y : ℝ → E} {T : ℝ}
    (hT : T ≤ S.duration) (hInit : y 0 = x)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hRegion : MapsTo y (Icc 0 T) S.region) : EqOn (S.curve x) y (Icc 0 T) := by
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S.region)
    (fun _ _ => S.field_lipschitz) (S.continuous_curve hx).continuousOn
    (fun _ ht => S.right_derivative hx ⟨ht.1, ht.2.trans_le hT⟩)
    (fun t _ => S.stays_in x hx t) (fun t ht => (hY t ht).continuousWithinAt)
    (fun t ht => right_derivative_of_closed_interval ht (hY t ⟨ht.1, ht.2.le⟩))
    (fun _ ht => hRegion ⟨ht.1, ht.2.le⟩) ((S.initial x).trans hInit.symm)

/-- Restarting a local trajectory agrees with the original segment whenever the restart stays
in the initial ball and the requested time is still within the original interval. -/
theorem curve_add_eq {x : E} (hx : x ∈ ball p S.radius) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ S.duration)
    (hRestart : S.curve x s ∈ ball p S.radius) : S.curve (S.curve x s) t = S.curve x (s + t) := by
  let shift (u : ℝ) := s + u
  have hShift : MapsTo shift (Icc 0 t) (Icc 0 S.duration) := fun _ hu =>
    ⟨add_nonneg hs hu.1, (add_le_add_left hu.2 _).trans hst⟩
  have hDeriv (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (S.curve x ∘ shift) (f (S.curve x (shift u))) (Icc 0 t) u := by
    have hAffine : HasDerivWithinAt shift (1 : ℝ) (Icc 0 t) u :=
      ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    simpa only [one_smul] using (S.derivative x hx _ (hShift hu)).scomp u hAffine hShift
  exact S.agrees_on hRestart (by linarith [hst]) (by simp [shift]) hDeriv
    (fun _ _ => S.stays_in x hx _) ⟨ht, le_rfl⟩

/-- The usual common Grönwall factor for all times in the segment. -/
noncomputable def timeMapConstant : ℝ≥0 :=
  ⟨Real.exp ((S.fieldConstant : ℝ) * S.duration), (Real.exp_pos _).le⟩

theorem dist_curve_le {x y : E} (hx : x ∈ ball p S.radius) (hy : y ∈ ball p S.radius)
    (t : ℝ) : dist (S.curve x t) (S.curve y t) ≤ (S.timeMapConstant : ℝ) * dist x y := by
  let u := projIcc 0 S.duration S.duration_pos.le t
  rw [← S.extend_time x hx t, ← S.extend_time y hy t]
  have h0 : dist (S.curve x 0) (S.curve y 0) ≤ dist x y := by simp only [S.initial, le_refl]
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => S.region)
    (fun _ _ => S.field_lipschitz) (S.continuous_curve hx).continuousOn
    (fun _ ht => S.right_derivative hx ht) (fun t _ => S.stays_in x hx t)
    (S.continuous_curve hy).continuousOn (fun _ ht => S.right_derivative hy ht)
    (fun t _ => S.stays_in y hy t) h0 u u.2
  rw [sub_zero] at h
  change dist (S.curve x u) (S.curve y u) ≤ Real.exp ((S.fieldConstant : ℝ) * S.duration) * dist x y
  rw [mul_comm (Real.exp _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left u.2.2 S.fieldConstant.coe_nonneg)) dist_nonneg)

theorem lipschitz_timeMap (t : ℝ) :
    LipschitzOnWith S.timeMapConstant (fun x => S.curve x t) (ball p S.radius) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => S.dist_curve_le hx hy t

/-- Grönwall's inequality for the reversed trajectories bounds the inverse of every time map. -/
theorem dist_le_timeMap {T : ℝ} (hT : T ∈ Icc 0 S.duration)
    {x y : E} (hx : x ∈ ball p S.radius) (hy : y ∈ ball p S.radius) :
    dist x y ≤ (S.timeMapConstant : ℝ) * dist (S.curve x T) (S.curve y T) := by
  let reverseTime (t : ℝ) := T - t
  have hReverse : MapsTo reverseTime (Icc 0 T) (Icc 0 S.duration) :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, (sub_le_self T ht.1).trans hT.2⟩
  have hDerivative (z : E) (hz : z ∈ ball p S.radius) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (S.curve z ∘ reverseTime) (-(f (S.curve z (reverseTime t)))) (Ici t) t := by
    apply right_derivative_of_closed_interval ht
    have hAffine : HasDerivWithinAt reverseTime (-1 : ℝ) (Icc 0 T) t :=
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    simpa only [neg_one_smul] using
      (S.derivative z hz _ (hReverse ⟨ht.1, ht.2.le⟩)).scomp t hAffine hReverse
  have hContinuous (z : E) (hz : z ∈ ball p S.radius) : Continuous (S.curve z ∘ reverseTime) :=
    (S.continuous_curve hz).comp (continuous_const.sub continuous_id)
  have hField : LipschitzOnWith S.fieldConstant (fun z => -f z) S.region := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [dist_neg_neg] using S.field_lipschitz.dist_le_mul z hz w hw
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => -f z) (s := fun _ => S.region)
    (fun _ _ => hField) (hContinuous x hx).continuousOn (hDerivative x hx)
    (fun _ _ => S.stays_in x hx _) (hContinuous y hy).continuousOn (hDerivative y hy)
    (fun _ _ => S.stays_in y hy _) (le_refl _) T ⟨hT.1, le_rfl⟩
  simp only [Function.comp_apply, reverseTime, sub_self, sub_zero, S.initial] at h
  change dist x y ≤ Real.exp ((S.fieldConstant : ℝ) * S.duration) * dist (S.curve x T) (S.curve y T)
  rw [mul_comm (Real.exp _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hT.2 S.fieldConstant.coe_nonneg)) dist_nonneg)

open MeasureTheory in
/-- A local time map pulls Haar-null sets back to null sets on its ball of initial points. -/
theorem null_preimage_timeMap [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {T : ℝ} (hT : T ∈ Icc 0 S.duration)
    {Z : Set E} (hZ : μ Z = 0) : μ (ball p S.radius ∩ (fun x => S.curve x T) ⁻¹' Z) = 0 :=
  null_preimage_on_of_dist_le μ μ rfl (fun _ hx _ hy => S.dist_le_timeMap hT hx hy) hZ

theorem continuousAt_uncurry {x : E} (hx : x ∈ ball p S.radius) (t : ℝ) :
    ContinuousAt (fun w : E × ℝ => S.curve w.1 w.2) (x, t) := by
  change Tendsto (fun w : E × ℝ => S.curve w.1 w.2) (𝓝 (x, t)) (𝓝 (S.curve x t))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L : ℝ := S.timeMapConstant
  have hL : 0 < L := Real.exp_pos _
  have hs : ∀ᶠ w : E × ℝ in 𝓝 (x, t), w.1 ∈ ball p S.radius :=
    continuous_fst.continuousAt (isOpen_ball.mem_nhds hx)
  have hdx : ∀ᶠ w : E × ℝ in 𝓝 (x, t), dist w.1 x < ε / (2 * L) :=
    Metric.tendsto_nhds.mp continuous_fst.continuousAt _ (by positivity)
  have hdt : ∀ᶠ w : E × ℝ in 𝓝 (x, t), dist (S.curve x w.2) (S.curve x t) < ε / 2 :=
    Metric.tendsto_nhds.mp ((S.continuous_curve hx).comp continuous_snd).continuousAt _ (by positivity)
  filter_upwards [hs, hdx, hdt] with w hw hwd hwt
  have hside : dist (S.curve w.1 w.2) (S.curve x w.2) < ε / 2 := by
    apply (S.dist_curve_le hw hx w.2).trans_lt
    calc
      L * dist w.1 x < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hwd hL
      _ = ε / 2 := by field_simp; ring
  exact (dist_triangle _ (S.curve x w.2) _).trans_lt (by linarith only [hside, hwt])

/-- An equilibrium gives the constant trajectory in the local flow family. -/
theorem stationary (h : f p = 0) : ∀ t ∈ Icc 0 S.duration, S.curve p t = p := by
  have hp : p ∈ ball p S.radius := mem_ball_self S.radius_pos
  exact S.agrees_on hp le_rfl rfl
    (fun t _ => by simpa only [h] using (hasDerivWithinAt_const t (Icc 0 S.duration) p))
    (fun _ _ => S.seed_subset hp)

/-- At an equilibrium, the linearization of a time map is the exponential of the Jacobian. -/
theorem timeMap_hasStrictFDerivAt [CompleteSpace E] (h : f p = 0) {D : E →L[ℝ] E}
    (hf : HasStrictFDerivAt f D p) {T : ℝ} (hT : T ∈ Icc 0 S.duration) :
    HasStrictFDerivAt (fun x => S.curve x T) (NormedSpace.exp ℝ (T • D)) p := by
  apply timeMap_derivative_eq_exp hT.1 hf S.curve S.initial
  · exact fun t ht => S.stationary h t ⟨ht.1, ht.2.trans hT.2⟩
  · exact fun t _ => S.continuousAt_uncurry (mem_ball_self S.radius_pos) t
  · filter_upwards [ball_mem_nhds p S.radius_pos] with x hx
    exact ⟨(S.continuous_curve hx).continuousOn,
      fun _ ht => S.right_derivative hx ⟨ht.1, ht.2.trans_le hT.2⟩⟩

end LocalFlowSegment

end HebbianPCA
