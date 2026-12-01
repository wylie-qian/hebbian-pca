import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Lindelof

open Set MeasureTheory Module
open scoped MeasureTheory

namespace HebbianPCA

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Within any coordinate patch where the inverse has a uniform Lipschitz
bound, the preimage of a volume-null set is null. All sets may be arbitrary. -/
theorem null_preimage_on_of_dist_le (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hd : finrank ℝ E = finrank ℝ F) {s : Set E} {f : E → F} {K : NNReal}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y))
    {N : Set F} (hN : ν N = 0) : μ (s ∩ f ⁻¹' N) = 0 := by
  let D := s ∩ f ⁻¹' N
  let g := Function.invFunOn f s
  have hi : InjOn f s := fun x hx y hy he => dist_le_zero.mp <| by
    simpa [he] using h x hx y hy
  have hg : LipschitzOnWith K g (f '' D) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [g,hi.leftInvOn_invFunOn hx.1,hi.leftInvOn_invFunOn hy.1] using h x hx.1 y hy.1
  have hs : μH[(finrank ℝ E : ℝ)] (f '' D) = 0 := by
    rw [hd]
    apply Measure.absolutelyContinuous_isAddHaarMeasure _ ν
    exact measure_mono_null (fun _ ⟨x,hx,hxy⟩ => hxy ▸ hx.2) hN
  have hh := hg.hausdorffMeasure_image_le (d := (finrank ℝ E : ℝ)) (by positivity)
  rw [hs,mul_zero] at hh
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ μH[(finrank ℝ E : ℝ)]
  change μH[(finrank ℝ E : ℝ)] D = 0
  rw [← hi.invFunOn_image (show D ⊆ s from inter_subset_left)]
  exact nonpos_iff_eq_zero.mp hh

/-- A countable cover extracts one null preimage on the whole flow domain
even if every initial point has its own inverse bound and neighborhood. -/
theorem null_preimage_on_of_locally_dist_le (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hd : finrank ℝ E = finrank ℝ F) {s : Set E} {f : E → F}
    (h : ∀ p ∈ s, ∃ B : Set E, IsOpen B ∧ p ∈ B ∧ ∃ K : NNReal,
      ∀ x ∈ B ∩ s, ∀ y ∈ B ∩ s, dist x y ≤ K * dist (f x) (f y))
    {N : Set F} (hN : ν N = 0) : μ (s ∩ f ⁻¹' N) = 0 := by
  classical
  choose B ho hp K hK using fun p : s => h p p.2
  obtain ⟨I,hI,hcover⟩ := (HereditarilyLindelof_LindelofSets s).elim_countable_subcover B ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩)
  apply measure_mono_null (t := ⋃ i ∈ I, (B i ∩ s) ∩ f ⁻¹' N)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx.1)
    obtain ⟨hiI,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiI,⟨⟨hxi,hx.1⟩,hx.2⟩⟩⟩
  · exact (measure_biUnion_null_iff hI).mpr fun i _ =>
      null_preimage_on_of_dist_le μ ν hd (hK i) hN

end HebbianPCA
