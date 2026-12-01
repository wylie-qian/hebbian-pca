import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Topology.Compactness.Lindelof

open Filter MeasureTheory Set

namespace HebbianPCA

/-- A local invariant expanding cone excludes positive-volume sets of nonescaping orbits.
The first factor contains the other coordinates and the second factor is unstable. -/
theorem cone_survivors_null {E U : Type*} [MetricSpace E] [MetricSpace U]
    [MeasurableSpace E] [MeasurableSpace U] (μ : Measure E) (ν : Measure U)
    [SFinite ν] [NoAtoms ν] {f : E × U → E × U} (hf : Measurable f)
    {B : Set (E × U)} (hB : MeasurableSet B) {L R : ℝ} (hL : 1 < L)
    (hbounded : ∀ x ∈ B, ∀ y ∈ B, dist x.2 y.2 ≤ R)
    (hcone : ∀ x ∈ B, ∀ y ∈ B, dist x.1 y.1 ≤ dist x.2 y.2 →
      dist (f x).1 (f y).1 ≤ dist (f x).2 (f y).2 ∧
      L * dist x.2 y.2 ≤ dist (f x).2 (f y).2) :
    μ.prod ν (⋂ n : ℕ, (f^[n]) ⁻¹' B) = 0 := by
  classical
  let S := ⋂ n : ℕ, (f^[n]) ⁻¹' B
  have hm : MeasurableSet S := MeasurableSet.iInter fun n => (hf.iterate n) hB
  have hsection (a : E) : (Prod.mk a ⁻¹' S).Subsingleton := by
    intro v hv w hw
    have hv' (n : ℕ) : f^[n] (a,v) ∈ B := mem_iInter.mp hv n
    have hw' (n : ℕ) : f^[n] (a,w) ∈ B := mem_iInter.mp hw n
    have h (n : ℕ) :
        dist (f^[n] (a,v)).1 (f^[n] (a,w)).1 ≤ dist (f^[n] (a,v)).2 (f^[n] (a,w)).2 ∧
        L^n * dist v w ≤ dist (f^[n] (a,v)).2 (f^[n] (a,w)).2 := by
      induction n with
      | zero => simp [dist_nonneg]
      | succ n ih =>
        have step := hcone _ (hv' n) _ (hw' n) ih.1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨step.1, (by rw [pow_succ', mul_assoc]; exact
          (mul_le_mul_of_nonneg_left ih.2 (le_trans zero_le_one hL.le)).trans step.2)⟩
    by_contra hn
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hL).atTop_mul_const (dist_pos.mpr hn)
    obtain ⟨n, hh⟩ := (ht.eventually_gt_atTop R).exists
    exact (not_lt_of_ge ((h n).2.trans (hbounded _ (hv' n) _ (hw' n)))) hh
  rw [Measure.prod_apply hm]
  simp only [funext (fun a => (hsection a).measure_zero ν), lintegral_zero]

/-- A strict derivative with a spectral gap in adapted product coordinates gives a
neighborhood in which the nonlinear iterates preserve and expand the unstable cone. -/
theorem local_expanding_cone {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {p : E × U} {f : E × U → E × U}
    {D : (E × U) →L[ℝ] (E × U)} (hf : HasStrictFDerivAt f D p) {a b : ℝ}
    (hab : a < b) (hb : 1 < b)
    (hlin : ∀ v : E × U, ‖v.1‖ ≤ ‖v.2‖ →
      ‖(D v).1‖ ≤ a * ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖(D v).2‖) :
    ∃ B : Set (E × U), IsOpen B ∧ p ∈ B ∧ ∃ L : ℝ, 1 < L ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x.1 y.1 ≤ dist x.2 y.2 →
        dist (f x).1 (f y).1 ≤ dist (f x).2 (f y).2 ∧
        L * dist x.2 y.2 ≤ dist (f x).2 (f y).2 := by
  let ε := min ((b - a) / 3) ((b - 1) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have h₁ : ε ≤ (b - a) / 3 := min_le_left _ _
  have h₂ : ε ≤ (b - 1) / 2 := min_le_right _ _
  obtain ⟨B, hopen, hp, herr⟩ := exists_nhds_square (hf.isLittleO.bound hε)
  refine ⟨B, hopen, hp, b - ε, by linarith, ?_⟩
  intro x hx y hy hxy
  simp only [dist_eq_norm] at hxy ⊢
  have h := herr (mk_mem_prod hx hy)
  let v := x - y
  let d := f x - f y
  change ‖d - D v‖ ≤ ε * ‖v‖ at h
  have hv : ‖v.1‖ ≤ ‖v.2‖ := hxy
  have hn : ‖v‖ = ‖v.2‖ := max_eq_right hv
  rw [hn] at h
  have he₁ := (norm_fst_le (d - D v)).trans h
  have he₂ := (norm_snd_le (d - D v)).trans h
  obtain ⟨hc, hu⟩ := hlin v hv
  have hc' := (norm_sub_norm_le d.1 (D v).1).trans he₁
  have hu' := norm_sub_norm_le (D v).2 d.2
  rw [norm_sub_rev] at hu'
  have hh := hu'.trans he₂
  change ‖d.1‖ ≤ ‖d.2‖ ∧ (b - ε) * ‖v.2‖ ≤ ‖d.2‖
  constructor
  · have hgap : (a + ε) * ‖v.2‖ ≤ (b - ε) * ‖v.2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · linarith

/-- A countable subcover handles the union over a possibly uncountable set of bad
limits. Pulling the trapped tails back only uses preservation of null preimages. -/
theorem null_basin_of_local_traps {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (f : X → X) (S : Set X)
    (hpre : ∀ N : Set X, μ N = 0 → μ (f ⁻¹' N) = 0)
    (hlocal : ∀ p ∈ S, ∃ B : Set X, IsOpen B ∧ p ∈ B ∧ μ (⋂ n : ℕ, f^[n] ⁻¹' B) = 0) :
    μ {x | ∃ p ∈ S, Tendsto (fun n : ℕ => f^[n] x) atTop (nhds p)} = 0 := by
  classical
  choose B ho hp hzero using fun p : S => hlocal p p.2
  obtain ⟨I, hI, hcover⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover B ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hp ⟨x,hx⟩⟩)
  let T := fun i : S => ⋂ n : ℕ, f^[n] ⁻¹' B i
  have hn (i : S) (n : ℕ) : μ (f^[n] ⁻¹' T i) = 0 := by
    induction n with
    | zero => exact hzero i
    | succ n ih => exact hpre _ ih
  apply measure_mono_null (t := ⋃ i ∈ I, ⋃ n : ℕ, f^[n] ⁻¹' T i)
  · rintro x ⟨p, hps, hlim⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hps)
    obtain ⟨hiI, hpi⟩ := mem_iUnion.mp hi
    obtain ⟨n, htail⟩ := eventually_atTop.mp (hlim ((ho i).mem_nhds hpi))
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, mem_iUnion.mpr ⟨n, ?_⟩⟩⟩
    exact mem_iInter.mpr fun m => by
      change f^[m] (f^[n] x) ∈ B i
      rw [← Function.iterate_add_apply]
      exact htail _ (Nat.le_add_left _ _)
  · exact (measure_biUnion_null_iff hI).mpr fun i _ => measure_iUnion_null_iff.mpr (hn i)

/-- In coordinates adapted to the unstable directions, a strict derivative with a
cone gap suffices for a null local survivor set. -/
theorem null_trap_of_derivative_gap {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace E] [MeasurableSpace U]
    [OpensMeasurableSpace (E × U)] (μ : Measure E) (ν : Measure U) [SFinite ν] [NoAtoms ν]
    {p : E × U} {f : E × U → E × U} (hmeas : Measurable f) {D : (E × U) →L[ℝ] (E × U)}
    (hf : HasStrictFDerivAt f D p) {a b : ℝ} (hab : a < b) (hb : 1 < b)
    (hlin : ∀ v : E × U, ‖v.1‖ ≤ ‖v.2‖ →
      ‖(D v).1‖ ≤ a * ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖(D v).2‖) :
    ∃ B : Set (E × U), IsOpen B ∧ p ∈ B ∧ μ.prod ν (⋂ n : ℕ, f^[n] ⁻¹' B) = 0 := by
  obtain ⟨B, hB, hp, L, hL, hcone⟩ := local_expanding_cone hf hab hb hlin
  let V := B ∩ Prod.snd ⁻¹' Metric.ball p.2 1
  have hV : IsOpen V := hB.inter (Metric.isOpen_ball.preimage continuous_snd)
  refine ⟨V, hV, ⟨hp, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  apply cone_survivors_null μ ν hmeas hV.measurableSet (R := 1 + 1) hL
  · intro x hx y hy
    have hx' : dist x.2 p.2 < 1 := hx.2
    have hy' : dist y.2 p.2 < 1 := hy.2
    exact (dist_triangle_right _ _ _).trans (add_le_add hx'.le hy'.le)
  · exact fun x hx y hy => hcone x hx.1 y hy.1

/-- Each limiting point may use different unstable coordinates. Pulling a null trap
back through a continuous change of variables preserves the local trapping property. -/
theorem pullback_null_trap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {φ : X → Y} (hφ : Continuous φ) (hnull : Measure.QuasiMeasurePreserving φ μ ν)
    {f : X → X} {g : Y → Y} (hfg : Function.Semiconj φ f g) {p : X}
    (htrap : ∃ B : Set Y, IsOpen B ∧ φ p ∈ B ∧ ν (⋂ n : ℕ, g^[n] ⁻¹' B) = 0) :
    ∃ B : Set X, IsOpen B ∧ p ∈ B ∧ μ (⋂ n : ℕ, f^[n] ⁻¹' B) = 0 := by
  obtain ⟨B, hB, hp, hzero⟩ := htrap
  refine ⟨φ ⁻¹' B, hB.preimage hφ, hp, measure_mono_null ?_ (hnull.preimage_null hzero)⟩
  intro x hx
  apply mem_iInter.mpr
  intro n
  change g^[n] (φ x) ∈ B
  rw [← hfg.iterate_right n x]
  exact mem_iInter.mp hx n

end HebbianPCA
