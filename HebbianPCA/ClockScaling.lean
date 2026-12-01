import HebbianPCA.FlowBasin
import HebbianPCA.CompressedError

open Filter Set
open scoped Matrix Topology

namespace HebbianPCA

variable {k n : ℕ}

/-- Clock dilation on independent extended coordinates. The weighted filters
are unchanged; the scaled inverse and the reciprocal clock both scale by r. -/
noncomputable def scaleClock (r : ℝ) : ExtendedCoordinates k n →L[ℝ] ExtendedCoordinates k n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((x.1.1,r • x.1.2),r * x.2)
      map_add' := fun x y => by ext <;> simp [mul_add]
      map_smul' := fun c x => by ext <;> simp [smul_smul, mul_left_comm, mul_comm,mul_assoc] }

private theorem symOf_scale (r : ℝ) (u : UpperTriangular k → ℝ) : symOf (r • u) = r • symOf u := by
  ext i j
  by_cases h : i ≤ j <;> simp [symOf,h]

theorem extendedField_scaleClock (q : ℝ) (A : Weight n n) (r : ℝ) (x : ExtendedCoordinates k n) :
    extendedField q A (scaleClock r x) = r • scaleClock r (extendedField q A x) := by
  let G := Matrix.of x.1.1
  let K := symOf x.1.2
  have h₁ : (r • K) * G * (q • A - Gᵀ * G) + ((1-q)*(r*x.2)) • G =
      r • (K * G * (q • A - Gᵀ * G) + ((1-q)*x.2) • G) := by
    simp only [Matrix.smul_mul,smul_add,smul_smul,← mul_assoc]
    rw [mul_comm (1-q) r]
  have h₂ : -((r • K) * G * Gᵀ * (r • K)) = r • (r • (-(K * G * Gᵀ * K))) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_neg]
  ext
  · change ((symOf (r • x.1.2) * G * (q • A - Gᵀ * G) + ((1-q)*(r*x.2)) • G) _ _) = _
    rw [symOf_scale]
    apply congrFun (congrFun h₁ _) _
  · change (-((symOf (r • x.1.2)) * G * Gᵀ * symOf (r • x.1.2))) _ _ = _
    rw [symOf_scale]
    apply congrFun (congrFun h₂ _) _
  · change -((r*x.2)*(r*x.2)) = r * (r * -(x.2*x.2))
    ring

theorem scaleClock_preserves_boundary {r : ℝ} (hr : 0 < r) {p : ExtendedCoordinates k n}
    (hp : p ∈ singularBoundary k n) : scaleClock r p ∈ singularBoundary k n := by
  change r * p.2 = 0 ∧ (symOf (r • p.1.2)).PosSemidef ∧ symOf (r • p.1.2) ≠ 0 ∧
    symOf (r • p.1.2) * Matrix.of p.1.1 = 0
  rw [symOf_scale]
  refine ⟨by rw [hp.1,mul_zero],psd_scale hp.2.1 hr.le,smul_ne_zero hr.ne' hp.2.2.1,?_⟩
  rw [Matrix.smul_mul,hp.2.2.2,smul_zero]

/-- Every point on the positive clock-dilation fiber of a boundary-convergent
transformed trajectory belongs to the null extended basin. -/
theorem scaled_initial_mem_singularBoundaryBasin {τ : ℝ} (hτ : 0 < τ) {A C : Weight n n}
    (hC : C*C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {p : ExtendedCoordinates k n} (hp : p ∈ singularBoundary k n)
    (hl : Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p)) {r : ℝ} (hr : 0 < r) :
    scaleClock r (extendedTrajectory τ C W M 1) ∈ singularBoundaryBasin (2*τ) A := by
  let g (s : ℝ) := 1+r*s
  let γ := extendedTrajectory τ C W M
  refine ⟨fun s => scaleClock r (γ (g s)),by simp [g,γ],?_,scaleClock r p,
    scaleClock_preserves_boundary hr hp,?_⟩
  · intro t ht
    have hm : MapsTo g (Ici 0) (Ici 1) := fun u hu => le_add_of_nonneg_right (mul_nonneg hr.le hu)
    have dg : HasDerivWithinAt g r (Ici 0) t := by
      simpa [g] using (((hasDerivAt_id t).const_mul r).const_add 1).hasDerivWithinAt (s := Ici 0)
    have dy := (h.solves_extendedField hτ hC hCs (hm ht)).scomp t dg hm
    have d := (scaleClock (k := k) (n := n) r).hasFDerivAt.comp_hasDerivWithinAt t dy
    simpa only [γ,extendedField_scaleClock,map_smul,Function.comp_apply] using d
  · exact (scaleClock r).continuous.continuousAt.tendsto.comp
      (hl.comp (tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.const_mul_atTop hr)))

end HebbianPCA
