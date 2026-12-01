import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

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

end HebbianPCA
