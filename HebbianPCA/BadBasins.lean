import HebbianPCA.ClockScaling
import HebbianPCA.ExtendedInitialization
import HebbianPCA.InteriorBasin
import HebbianPCA.NullSlice

open Set MeasureTheory Filter
open scoped Topology Matrix

namespace HebbianPCA

variable {k n : ℕ}

/-- The union of all singular boundary point basins, measured in the original
weight and symmetric lateral initial coordinates at their prescribed clock. -/
theorem original_boundary_basin_null {τ : ℝ} (hτ : 0 < τ) (hkn : k < n) {A C : Weight n n}
    (hA : A.PosDef) (hC : C*C = A) (hCs : C.IsSymm) :
    volume {x : InitialCoordinates k n | ∃ W M, IsSolution τ A W M ∧ W 0 = Matrix.of x.1 ∧
      M 0 = symOf x.2 ∧ ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p)} = 0 := by
  have hdet : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hd := congrArg Matrix.det hC
    rw [Matrix.det_mul,h,zero_mul] at hd
    exact hA.det_pos.ne' hd.symm
  have hbad := extendedInitialCoordinates_null_preimage hdet
    (singularBoundaryBasin_null (k := k) hkn (show 0 < 2*τ by positivity) hA)
  apply null_of_interval_fibers volume (a := 1) (b := 2) (by norm_num) hbad
  rintro x ⟨W,M,hs,hW,hM,p,hp,hl⟩ r hr
  have hr' : 0 < r := zero_lt_one.trans hr.1
  have hpoint : (symOf x.2).PosDef := hM ▸ (hs 0 left_mem_Ici).1
  refine ⟨⟨hpoint,hr'⟩,?_⟩
  have hh := scaled_initial_mem_singularBoundaryBasin hτ hC hCs hs hp hl hr'
  have eq : scaleClock r (extendedTrajectory τ C W M 1) = extendedInitialCoordinates C (x,r) := by
    ext <;> simp [scaleClock,extendedTrajectory,weightedFilters,scaledInverse,
      originalTime,extendedInitialCoordinates,encodeWeights,filters,hW,hM,Matrix.smul_apply]
  rwa [eq] at hh

/-- In the original initialization space both the boundary point alternative
and the nonprincipal interior point alternative occur only on a null set. -/
theorem almostEvery_excludes_bad_point_limits {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hkn : k < n) {A C : Weight n n} (hA : A.PosDef) (hC : C*C = A) (hCs : C.IsSymm)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k) :
    ForAlmostEverySolution (k := k) τ A (fun W M =>
      (∀ p ∈ singularBoundary k n, ¬ Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p)) ∧
      ∀ s, IsEquilibrium τ A s → Tendsto (fun t => (W t,M t)) atTop (𝓝 s) →
        s ∈ principalEquilibria τ A c) := by
  classical
  have hB := original_boundary_basin_null hτ hkn hA hC hCs
  have hI := nonprincipal_interior_basin_null hτ hhalf hA hc
  refine ⟨_,measure_union_null hB hI,?_⟩
  intro x hx hM W M hs hW₀ hM₀
  refine ⟨fun p hp ht => hx (Or.inl ⟨W,M,hs,hW₀,hM₀,p,hp,ht⟩),?_⟩
  rintro ⟨w,m⟩ heq ht
  by_contra hwrong
  let y := encodeWeights w m
  have hy : (Matrix.of y.1,symOf y.2) = (w,m) := by
    change (w,symOf (fun ij : UpperTriangular k => m ij.1.1 ij.1.2)) = (w,m)
    rw [symOf_restrict_upper (show m.IsSymm by simpa using heq.1.isHermitian.eq)]
  apply hx (Or.inr ⟨hM,y,hy ▸ heq,hy ▸ hwrong,?_⟩)
  have enc : Continuous (fun z : State k n => encodeWeights z.1 z.2) := by
    exact continuous_fst.prodMk (continuous_pi fun ij =>
      (continuous_apply_apply ij.1.1 ij.1.2).comp continuous_snd)
  exact (enc.continuousAt.tendsto.comp ht).congr' ((eventually_ge_atTop (0:ℝ)).mono
    (fun t ht => hs.encode_eq_synapticFlow hτ hA.posSemidef hW₀ hM₀ ht))

end HebbianPCA
