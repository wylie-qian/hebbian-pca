import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace HebbianPCA

/-- In flow-box coordinates, a null set containing the full time fibers above a set of
initial conditions forces that set to be null, even without its measurability. -/
theorem null_of_interval_fibers {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {bad : Set E} {cover : Set (E × ℝ)} {a b : ℝ} (hab : a < b)
    (hnull : μ.prod volume cover = 0)
    (hfibers : ∀ x ∈ bad, ∀ t ∈ Ioo a b, (x, t) ∈ cover) : μ bad = 0 := by
  have hsub : bad ×ˢ Ioo a b ⊆ cover := fun p hp => hfibers p.1 hp.1 p.2 hp.2
  have hz := measure_mono_null hsub hnull
  rw [Measure.prod_prod, Real.volume_Ioo] at hz
  exact (mul_eq_zero.mp hz).resolve_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

end HebbianPCA
