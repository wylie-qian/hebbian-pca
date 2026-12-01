import HebbianPCA.BoundaryTrap
import HebbianPCA.GlobalFlow

open Set MeasureTheory Filter Metric
open scoped Topology

namespace HebbianPCA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tail_mem_local_trap {f : E → E} {p : E} (S : LocalFlowSegment f p)
    {V : Set E} (hV : V ⊆ ball p S.radius) {γ : ℝ → E} {m : ℕ}
    (htail : ∀ t : ℝ, m ≤ t → γ t ∈ V)
    (hder : ∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Ici 0) t) :
    γ m ∈ ⋂ j : ℕ, (fun x => S.curve x S.duration)^[j] ⁻¹' V := by
  let T := S.duration
  have hstep (s : ℝ) (hs : m ≤ s) : S.curve (γ s) T = γ (s + T) := by
    let g (u : ℝ) := s+u
    have hm : MapsTo g (Icc 0 T) (Ici 0) := fun u hu => add_nonneg
      ((Nat.cast_nonneg m).trans hs) hu.1
    apply S.agrees_on (hV (htail s hs)) (y := γ ∘ g) (T := T) le_rfl
      (by simp [g]) _ _ (show T ∈ Icc 0 T from ⟨S.duration_pos.le,le_rfl⟩)
    · intro u hu
      have dg : HasDerivWithinAt g 1 (Icc 0 T) u := ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      simpa only [one_smul] using (hder _ (hm hu)).scomp u dg hm
    · exact fun u hu => S.seed_subset (hV (htail (s+u) (hs.trans (le_add_of_nonneg_right hu.1))))
  have hiter (j : ℕ) : (fun x => S.curve x T)^[j] (γ m) = γ (m + (j : ℝ)*T) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,hstep _ (le_add_of_nonneg_right (mul_nonneg
        (Nat.cast_nonneg j) S.duration_pos.le)),Nat.cast_succ,add_mul,one_mul,add_assoc]
  exact mem_iInter.mpr fun j => by
    change (fun x => S.curve x T)^[j] (γ m) ∈ V
    rw [hiter]
    exact htail _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) S.duration_pos.le))

/-- A null local trap at each possible limit gives a null initial basin for
actual continuous-time trajectories. The bad initial set and the set of limits
need not be measurable, and local sample durations can depend on the limit. -/
theorem null_basin_continuous_flow (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {f : E → E} {U P : Set E} (hU : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (htrap : ∀ p ∈ P, ∃ S : LocalFlowSegment f p, ∃ V : Set E,
      IsOpen V ∧ p ∈ V ∧ V ⊆ ball p S.radius ∧ μ (⋂ j : ℕ, (fun x => S.curve x S.duration)^[j] ⁻¹' V) = 0) :
    μ {x | ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, 0 ≤ t → γ t ∈ U ∧
      HasDerivWithinAt γ (f (γ t)) (Ici 0) t) ∧ ∃ p ∈ P, Tendsto γ atTop (𝓝 p)} = 0 := by
  classical
  let B := {x | ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, 0 ≤ t → γ t ∈ U ∧
      HasDerivWithinAt γ (f (γ t)) (Ici 0) t) ∧ ∃ p ∈ P, Tendsto γ atTop (𝓝 p)}
  let X (x : E) := if h : x ∈ B then h.choose else fun _ : ℝ => x
  have hx {x} (h : x ∈ B) : X x 0 = x ∧ (∀ t, 0 ≤ t → X x t ∈ U ∧
      HasDerivWithinAt (X x) (f (X x t)) (Ici 0) t) ∧ ∃ p ∈ P, Tendsto (X x) atTop (𝓝 p) := by
    simpa only [X,dif_pos h] using h.choose_spec
  choose S V ho hp hV hzero using fun p : P => htrap p p.2
  obtain ⟨I,hI,hcover⟩ := (HereditarilyLindelof_LindelofSets P).elim_countable_subcover V ho
    (fun x hh => mem_iUnion.mpr ⟨⟨x,hh⟩,hp ⟨x,hh⟩⟩)
  let N (i : P) := ⋂ j : ℕ, (fun x => (S i).curve x (S i).duration)^[j] ⁻¹' V i
  have hpre (i : P) (m : ℕ) : μ (B ∩ (fun x => X x (m : ℝ)) ⁻¹' N i) = 0 := by
    apply null_preimage_on_of_locally_dist_le μ μ rfl _ (hzero i)
    intro p hpb
    obtain ⟨δ,hδ,K,hK⟩ := finite_time_flow_dist_bounds_near hU hf (s := B) (X := X) (T := (m:ℝ))
      (fun x h => (hx h).1) (fun x h t ht => ⟨((hx h).2.1 t ht.1).1,
        ((hx h).2.1 t ht.1).2.mono Icc_subset_Ici_self⟩) hpb
    exact ⟨ball p δ,isOpen_ball,mem_ball_self hδ,K,fun x a y b => (hK _ ⟨Nat.cast_nonneg _,le_rfl⟩ x a y b).2⟩
  apply measure_mono_null (t := ⋃ i ∈ I, ⋃ m : ℕ, B ∩ (fun x => X x (m : ℝ)) ⁻¹' N i)
  · intro x hxb
    obtain ⟨p,hpP,hlim⟩ := (hx hxb).2.2
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hpP)
    obtain ⟨hiI,hpi⟩ := mem_iUnion.mp hi
    obtain ⟨s,hs⟩ := eventually_atTop.mp (hlim ((ho i).mem_nhds hpi))
    obtain ⟨m,hm⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiI,mem_iUnion.mpr ⟨m,hxb,
      tail_mem_local_trap (S i) (hV i) (fun t ht => hs t (hm.trans ht)) (fun t ht => ((hx hxb).2.1 t ht).2)⟩⟩⟩
  · exact (measure_biUnion_null_iff hI).mpr fun i _ => measure_iUnion_null_iff.mpr (hpre i)

def singularBoundary (k n : ℕ) : Set (ExtendedCoordinates k n) :=
  {p | p.2 = 0 ∧ (symOf p.1.2).PosSemidef ∧ symOf p.1.2 ≠ 0 ∧ symOf p.1.2 * Matrix.of p.1.1 = 0}

def singularBoundaryBasin {k n : ℕ} (q : ℝ) (A : Weight n n) : Set (ExtendedCoordinates k n) :=
  {x | ∃ γ : ℝ → ExtendedCoordinates k n, γ 0 = x ∧ (∀ t, 0 ≤ t →
    HasDerivWithinAt γ (extendedField q A (γ t)) (Ici 0) t) ∧
    ∃ p ∈ singularBoundary k n, Tendsto γ atTop (𝓝 p)}

/-- All globally defined forward trajectories approaching a single singular
boundary equilibrium form a null initial basin in the full extended space. -/
theorem singularBoundaryBasin_null {k n : ℕ} (hkn : k < n) {q : ℝ} (hq : 0 < q)
    {A : Weight n n} (hA : A.PosDef) :
    volume (singularBoundaryBasin (k := k) q A) = 0 := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ExtendedCoordinates k n)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) (volume : Measure ℝ)
  have h := null_basin_continuous_flow (volume : Measure (ExtendedCoordinates k n))
    (P := singularBoundary k n) (U := univ) isOpen_univ
    (fun x _ => (contDiff_extendedField q A).contDiffAt (x := x)) (fun p hp => by
      obtain ⟨S,hS⟩ := singular_boundary_null_trap hkn hq hA p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      exact ⟨S,hS _ ⟨S.duration_pos,le_rfl⟩⟩)
  simpa only [mem_univ,true_and,singularBoundaryBasin] using h

end HebbianPCA
