import HebbianPCA.BoundaryChart
import HebbianPCA.LocalFlow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory Metric Filter
open scoped Topology

namespace HebbianPCA

/-- A local flow whose time derivative has an expanding cone in linear
coordinates has a null set of trajectories staying in a small neighborhood.
The conclusion concerns the original local time map, including when its
extension outside the initial ball fails to be measurable. -/
theorem null_local_flow_trap {E B U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure E) (ν : Measure B) (η : Measure U) [Measure.IsAddHaarMeasure μ]
    [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure η] [NoAtoms η]
    {f : E → E} {p : E} (S : LocalFlowSegment f p) {t : ℝ}
    {D : E →L[ℝ] E} (hder : HasStrictFDerivAt (fun x => S.curve x t) D p)
    (e : E ≃L[ℝ] B × U) {d h : ℝ} (hd : d < h) (hh : 1 < h)
    (hc : ∀ v : B × U, ‖v.1‖ ≤ ‖v.2‖ → ‖(e (D (e.symm v))).1‖ ≤ d * ‖v.2‖ ∧
      h * ‖v.2‖ ≤ ‖(e (D (e.symm v))).2‖) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ ball p S.radius ∧
      μ (⋂ n : ℕ, (fun x => S.curve x t)^[n] ⁻¹' V) = 0 := by
  classical
  let O := ball p S.radius
  let F := O.piecewise (fun x => S.curve x t) (fun _ => p)
  have hF : Measurable F := (S.lipschitz_timeMap t).continuousOn.measurable_piecewise
    continuousOn_const isOpen_ball.measurableSet
  have heq : F =ᶠ[𝓝 p] (fun x => S.curve x t) := by
    filter_upwards [ball_mem_nhds p S.radius_pos] with x hx using piecewise_eq_of_mem O _ _ hx
  have hdF := hder.congr_of_eventuallyEq heq.symm
  let G := fun y => e (F (e.symm y))
  have hdF' : HasStrictFDerivAt F D (e.symm (e p)) := by simpa using hdF
  have hdG := e.hasStrictFDerivAt.comp (e p) (hdF'.comp (e p) e.symm.hasStrictFDerivAt)
  obtain ⟨N,hN,hpN,hzero⟩ := null_trap_of_derivative_gap ν η
    (f := G) (e.continuous.measurable.comp (hF.comp e.symm.continuous.measurable)) hdG hd hh hc
  let V := O ∩ e ⁻¹' N
  refine ⟨V,isOpen_ball.inter (hN.preimage e.continuous),⟨mem_ball_self S.radius_pos,hpN⟩,
    inter_subset_left,?_⟩
  have hpull := null_preimage_on_of_dist_le μ (ν.prod η) e.toLinearEquiv.finrank_eq
    (s := univ) (f := e) (K := ‖e.symm.toContinuousLinearMap‖₊)
    (fun x _ y _ => by simpa using e.symm.lipschitz.dist_le_mul (e x) (e y)) hzero
  apply measure_mono_null _ hpull
  intro x hx
  refine ⟨mem_univ _,mem_iInter.mpr fun n => ?_⟩
  have hmem (m : ℕ) : (fun x => S.curve x t)^[m] x ∈ V := mem_iInter.mp hx m
  have heq' (m : ℕ) : G^[m] (e x) = e ((fun x => S.curve x t)^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      change e (F (e.symm (e _))) = _
      rw [e.symm_apply_apply]
      exact congrArg e (piecewise_eq_of_mem O _ _ (hmem m).1)
  change G^[n] (e x) ∈ N
  rw [heq']
  exact (hmem n).2

/-- For every singular boundary equilibrium of the compactified original
system, a sufficiently small neighborhood has a Haar-null set of points that
stay in it under every iterate of a positive local time map. -/
theorem singular_boundary_null_trap {k n : ℕ} (hkn : k < n) {q : ℝ} (hq : 0 < q)
    {A : Weight n n} (hA : A.PosDef) (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hK : (symOf p.1.2).PosSemidef) (hne : symOf p.1.2 ≠ 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    ∃ S : LocalFlowSegment (extendedField q A) p, ∀ t ∈ Ioc 0 S.duration,
      ∃ V : Set (ExtendedCoordinates k n), IsOpen V ∧ p ∈ V ∧ V ⊆ ball p S.radius ∧
        volume (⋂ m : ℕ, (fun x => S.curve x t)^[m] ⁻¹' V) = 0 := by
  classical
  have hs := (contDiff_extendedField (k := k) q A).contDiffAt (x := p)
  obtain ⟨S⟩ := exists_localFlowSegment hs
  refine ⟨S,fun t ht => ?_⟩
  obtain ⟨a,hj,e,d,h,hd,hh,hc⟩ := boundary_linear_cone hkn hq ht.1 hA p hμ hK hne hKG
  letI : Nonempty {i // ¬ a i ≤ 0} := hj
  have hder := S.timeMap_hasStrictFDerivAt (extendedField_eq_zero_on_boundary q A p hμ hKG)
    (hs.hasStrictFDerivAt le_rfl) (show t ∈ Icc 0 S.duration from ⟨ht.1.le,ht.2⟩)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ExtendedCoordinates k n)) := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) (volume : Measure ℝ)
  exact null_local_flow_trap volume Measure.addHaar Measure.addHaar S hder e hd hh hc

end HebbianPCA
