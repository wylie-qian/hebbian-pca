import HebbianPCA.Instability
import HebbianPCA.Compactification
import HebbianPCA.FlowLinearization
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped Matrix Topology
open Filter Set

namespace HebbianPCA

variable {k n : ℕ}

/-- Coordinates for the polynomial extension, ordered as filters, upper triangle
of the scaled inverse, and reciprocal time. -/
abbrev ExtendedCoordinates (k n : ℕ) := InitialCoordinates k n × ℝ

noncomputable def extendedField (q : ℝ) (A : Weight n n) (x : ExtendedCoordinates k n) :
    ExtendedCoordinates k n :=
  let G : Weight k n := x.1.1
  let K := symOf x.1.2
  ((K * G * (q • A - Gᵀ * G) + ((1-q) * x.2) • G,
    fun ij => (-(K * G * Gᵀ * K)) ij.1.1 ij.1.2), -(x.2 * x.2))

private theorem smooth_sym_entry (i j : Fin k) :
    ContDiff ℝ 1 (fun x : ExtendedCoordinates k n => symOf x.1.2 i j) := by
  by_cases h : i ≤ j <;> simp only [symOf, Matrix.of_apply, h, dite_true, dite_false] <;>
    exact (contDiff_apply ℝ ℝ _).comp (contDiff_snd.comp contDiff_fst)

noncomputable def extendedTrajectory (τ : ℝ) (C : Weight n n) (W : ℝ → Weight k n)
    (M : ℝ → Weight k k) (u : ℝ) : ExtendedCoordinates k n :=
  ((weightedFilters τ C W M u, fun ij => scaledInverse τ M u ij.1.1 ij.1.2),u⁻¹)

/-- The transformed trajectory of each original solution solves this vector field
in independent coordinates, including the initial time `u = 1`. -/
theorem IsSolution.solves_extendedField {τ : ℝ} (hτ : 0 < τ) {A C : Weight n n}
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {u : ℝ} (hu : 1 ≤ u) :
    HasDerivWithinAt (extendedTrajectory τ C W M)
      (extendedField (2*τ) A (extendedTrajectory τ C W M u)) (Ici 1) u := by
  obtain ⟨dK,dG⟩ := h.hasDerivWithinAt_compactification hτ hC hCs hu
  have hsym := symOf_restrict_upper (h.scaledInverse_isSymm hτ.le hu)
  unfold extendedTrajectory extendedField
  simp only [hsym]
  apply HasDerivWithinAt.prodMk
  · apply HasDerivWithinAt.prodMk
    · exact hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => dG i j
    · exact hasDerivWithinAt_pi.mpr fun ij => dK ij.1.1 ij.1.2
  · simpa only [sq] using hasDerivWithinAt_reciprocalTime hu

/-- The extension is smooth through the entire zero-reciprocal-time face. -/
theorem contDiff_extendedField (q : ℝ) (A : Weight n n) :
    ContDiff ℝ 1 (extendedField (k := k) q A) := by
  have hG (i : Fin k) (j : Fin n) : ContDiff ℝ 1 (fun x : ExtendedCoordinates k n => x.1.1 i j) :=
    (contDiff_apply_apply ℝ ℝ i j).comp (contDiff_fst.comp contDiff_fst)
  unfold extendedField
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.sub_apply]
      apply ContDiff.add
      · apply ContDiff.sum
        intro l _
        apply ContDiff.mul
        · exact ContDiff.sum fun m _ => (smooth_sym_entry i m).mul (hG m l)
        · exact contDiff_const.sub (ContDiff.sum fun m _ => (hG m l).mul (hG m j))
      · exact (contDiff_const.mul contDiff_snd).mul (hG i j)
    · refine contDiff_pi.mpr fun ij => ?_
      simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact (ContDiff.sum fun l _ => (ContDiff.sum fun m _ =>
        (ContDiff.sum fun j _ => (smooth_sym_entry ij.1.1 j).mul (hG j m)).mul
          (hG l m)).mul (smooth_sym_entry l ij.1.2)).neg
  · exact (contDiff_snd.mul contDiff_snd).neg

/-- The full derivative, in the symmetric phase space used for Lebesgue measure,
has a strictly positive eigenvalue at every singular boundary equilibrium. -/
theorem boundaryField_positive_eigenvalue (hkn : k < n) {q : ℝ} (hq : 0 < q)
    {A : Weight n n} (hA : A.PosDef) (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hK : (symOf p.1.2).PosSemidef) (hne : symOf p.1.2 ≠ 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    ∃ v : ExtendedCoordinates k n, ∃ c : ℝ, v ≠ 0 ∧ 0 < c ∧
      fderiv ℝ (extendedField q A) p v = c • v := by
  let K := symOf p.1.2
  let G : Weight k n := p.1.1
  obtain ⟨Δ,c,hc,hΔ,he⟩ := exists_positive_eigenmatrix_of_boundary_block hkn hA hq G hK hne
  let v : ExtendedCoordinates k n := ((Δ,0),0)
  refine ⟨v,c,fun hv => hΔ (congrArg (fun y : ExtendedCoordinates k n => y.1.1) hv),hc,?_⟩
  let path : ℝ → ExtendedCoordinates k n := fun s => ((G + s • Δ,p.1.2),0)
  have hp : path 0 = p := by ext <;> simp [path,G,hμ]
  have dG : HasDerivAt (fun s : ℝ => fun i j => (G + s • Δ) i j)
      (fun i j => Δ i j) 0 := by
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
      simpa [Matrix.add_apply, Matrix.smul_apply] using
        ((hasDerivAt_mul_const (x := (0:ℝ)) (Δ i j)).const_add (G i j))
  have dp : HasDerivAt path v 0 := (dG.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have df := (contDiff_extendedField (k := k) q A).differentiable le_rfl
  have hd := (df (path 0)).hasFDerivAt.comp_hasDerivAt 0 dp
  obtain ⟨dK,dF⟩ := boundary_linearization_on_G q A (symOf_isSymm p.1.2) hKG Δ
  have dF' : HasDerivAt (fun s : ℝ => fun i j => (K * (G + s • Δ) * (q • A - (G + s • Δ)ᵀ * (G + s • Δ))) i j)
      (fun i j => (c • Δ) i j) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    rw [← he]
    exact dF i j
  have dK' : HasDerivAt (fun s : ℝ => fun ij : UpperTriangular k =>
      (-(K * (G+s • Δ) * (G+s • Δ)ᵀ * K)) ij.1.1 ij.1.2) 0 0 :=
    hasDerivAt_pi.mpr fun ij => dK ij.1.1 ij.1.2
  have rate : HasDerivAt ((extendedField q A) ∘ path) (c • v) 0 := by
    simpa [Function.comp_def,extendedField,path,v,K,Prod.smul_mk] using
      ((dF'.prodMk dK').prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  simpa only [hp] using hd.unique rate

theorem extendedField_eq_zero_on_boundary (q : ℝ) (A : Weight n n)
    (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) : extendedField q A p = 0 := by
  let G : Weight k n := p.1.1
  change symOf p.1.2 * G = 0 at hKG
  unfold extendedField
  dsimp only
  dsimp only [G] at hKG
  simp only [hKG,hμ,mul_zero,zero_smul,Matrix.zero_mul,add_zero,neg_zero]
  rfl

/-- Every positive-time map of the local extended flow has an expanding
direction at a singular equilibrium. -/
theorem boundary_timeMap_has_expanding_eigenvalue (hkn : k < n) {q T : ℝ}
    (hq : 0 < q) (hT : 0 < T) {A : Weight n n} (hA : A.PosDef)
    (p : ExtendedCoordinates k n) (hμ : p.2 = 0) (hK : (symOf p.1.2).PosSemidef)
    (hne : symOf p.1.2 ≠ 0) (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0)
    (X : ExtendedCoordinates k n → ℝ → ExtendedCoordinates k n) (h₀ : ∀ v, X v 0 = v)
    (hstat : ∀ t ∈ Icc 0 T, X p t = p)
    (hjoint : ∀ t ∈ Icc 0 T, ContinuousAt (fun w : ExtendedCoordinates k n × ℝ => X w.1 w.2) (p,t))
    (hsol : ∀ᶠ v in 𝓝 p, ContinuousOn (X v) (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (X v) (extendedField q A (X v t)) (Ici t) t) :
    ∃ v : ExtendedCoordinates k n, ∃ r : ℝ, v ≠ 0 ∧ 1 < r ∧
      fderiv ℝ (fun x => X x T) p v = r • v := by
  obtain ⟨v,c,hv,hc,he⟩ := boundaryField_positive_eigenvalue hkn hq hA p hμ hK hne hKG
  have hf := (contDiff_extendedField (k := k) q A).contDiffAt (x := p) |>.hasStrictFDerivAt le_rfl
  have hd := timeMap_derivative_eq_exp hT.le hf X h₀ hstat hjoint hsol
  refine ⟨v,Real.exp (T*c),hv,Real.one_lt_exp_iff.mpr (mul_pos hT hc),?_⟩
  rw [hd.hasFDerivAt.fderiv]
  exact exp_apply_eigenvector _ he T

end HebbianPCA
