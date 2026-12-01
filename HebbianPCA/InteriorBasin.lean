import HebbianPCA.ConeEscape
import HebbianPCA.GlobalFlow
import HebbianPCA.InteriorCone
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Null attraction basins of the nonprincipal interior equilibria. -/

open Filter MeasureTheory Set
open scoped Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- A sufficiently small neighborhood of a nonprincipal interior equilibrium has
a null survivor set under any fixed positive time map of the original flow. -/
theorem nonprincipal_equilibrium_synapticFlow_null_trap {τ T : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1 / 2) (hT : 0 < T) {A : Weight n n} (hA : A.PosDef) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c) :
    ∃ V : Set (InitialCoordinates k n), IsOpen V ∧ p ∈ V ∧
      volume (⋂ m : ℕ, (fun x => synapticFlow hτ hA.posSemidef x T)^[m] ⁻¹' V) = 0 := by
  classical
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  obtain ⟨m, r, hUnstable, e, b, hb, hCone⟩ :=
    nonprincipal_equilibrium_exponential_cone hτ hhalf hT hAs hc heq hwrong
  let I := {i : Fin m // r i ≤ 0}
  let U := {i : Fin m // ¬r i ≤ 0}
  letI : Nonempty U := hUnstable
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  let μ : Measure (I → ℝ) := Measure.addHaar
  let ν : Measure (U → ℝ) := Measure.addHaar
  let F := fun x : InitialCoordinates k n => synapticFlow hτ hA.posSemidef x T
  let G := fun y : (I → ℝ) × (U → ℝ) => e (F (e.symm y))
  let D := NormedSpace.exp ℝ (T • fderiv ℝ (coordinateField τ A) p)
  have hAdmissible : p ∈ admissibleCoordinates k n := heq.1
  have hField : coordinateField τ A p = 0 := by
    have hW : rhsW A (Matrix.of p.1) (symOf p.2) = 0 := heq.2.1
    have hM : rhsM τ A (Matrix.of p.1) (symOf p.2) = 0 := heq.2.2
    simp [coordinateField, hW, hM]
    exact ⟨rfl, rfl⟩
  have hMeas : Measurable F := synapticFlow_measurable hτ hA.posSemidef hT.le
  have hDeriv : HasStrictFDerivAt F D p :=
    synapticFlow_timeMap_hasStrictFDerivAt hτ hA.posSemidef hAdmissible hField hT.le
  have hDeriv' : HasStrictFDerivAt F D (e.symm (e p)) := by simpa using hDeriv
  have hDerivG := e.hasStrictFDerivAt.comp (e p) (hDeriv'.comp (e p) e.symm.hasStrictFDerivAt)
  obtain ⟨N, hN, hpN, hNull⟩ := null_trap_of_derivative_gap μ ν (f := G)
    (e.continuous.measurable.comp (hMeas.comp e.symm.continuous.measurable)) hDerivG hb hb
    (fun v hv => by simpa only [one_mul] using hCone v hv)
  let V := e ⁻¹' N
  refine ⟨V, hN.preimage e.continuous, hpN, ?_⟩
  have hPull := null_preimage_on_of_dist_le volume (μ.prod ν) e.toLinearEquiv.finrank_eq
    (s := univ) (f := e) (K := ‖e.symm.toContinuousLinearMap‖₊)
    (fun x _ y _ => by simpa using e.symm.lipschitz.dist_le_mul (e x) (e y)) hNull
  have hSemi : Function.Semiconj e F G := by
    intro x
    exact (congrArg (fun w => e (F w)) (e.symm_apply_apply x)).symm
  apply measure_mono_null _ hPull
  intro x hx
  refine ⟨mem_univ _, mem_iInter.mpr fun i => ?_⟩
  change G^[i] (e x) ∈ N
  rw [← hSemi.iterate_right i x]
  exact mem_iInter.mp hx i

/-- The union of the attraction basins of all nonprincipal interior equilibria
has zero Lebesgue measure in the original independent coordinates. -/
theorem nonprincipal_interior_basin_null {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    volume {x : InitialCoordinates k n | x ∈ admissibleCoordinates k n ∧
      ∃ p : InitialCoordinates k n, IsEquilibrium τ A (Matrix.of p.1, symOf p.2) ∧
        (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c ∧
        Tendsto (synapticFlow hτ hA.posSemidef x) atTop (𝓝 p)} = 0 := by
  let F := fun x : InitialCoordinates k n => synapticFlow hτ hA.posSemidef x 1
  let S : Set (InitialCoordinates k n) := {p | IsEquilibrium τ A (Matrix.of p.1, symOf p.2) ∧
    (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c}
  have hN := null_basin_of_local_traps volume F S
    (fun _ h => synapticFlow_preimage_null hτ hA.posSemidef zero_le_one h)
    (fun _ hp => nonprincipal_equilibrium_synapticFlow_null_trap hτ hhalf zero_lt_one hA hc hp.1 hp.2)
  apply measure_mono_null _ hN
  rintro x ⟨hx, p, heq, hwrong, hlim⟩
  refine ⟨p, ⟨heq, hwrong⟩, ?_⟩
  have ht := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  convert ht using 1
  funext i
  simpa only [F, Function.comp_apply, mul_one] using
    synapticFlow_iterate hτ hA.posSemidef hx (T := 1) zero_le_one i

end HebbianPCA
