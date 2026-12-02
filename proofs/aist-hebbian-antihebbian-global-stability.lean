import OMAStatements.S_aist_hebbian_antihebbian_global_stability

section
open Filter MeasureTheory Set
namespace HebbianPCA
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
end HebbianPCA
end
section
open Filter MeasureTheory Set
open scoped Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
abbrev Weight (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ
abbrev State (k n : ℕ) := Weight k n × Weight k k
abbrev UpperTriangular (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}
abbrev InitialCoordinates (k n : ℕ) := (Fin k → Fin n → ℝ) × (UpperTriangular k → ℝ)
def symOf (u : UpperTriangular k → ℝ) : Weight k k :=
  Matrix.of fun i j => if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩
theorem symOf_isSymm (u : UpperTriangular k → ℝ) : (symOf u).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symOf, Matrix.transpose_apply, h.le, not_le_of_gt h]
  · rfl
  · simp [symOf, Matrix.transpose_apply, h.le, not_le_of_gt h]
theorem symOf_restrict_upper {M : Weight k k} (hM : M.IsSymm) :
    symOf (fun ij => M ij.1.1 ij.1.2) = M := by
  ext i j
  by_cases h : i ≤ j
  · simp [symOf, h]
  · simpa [symOf, h] using congrArg (fun X : Weight k k => X i j) hM.eq
noncomputable def filters (W : Weight k n) (M : Weight k k) : Weight k n := M⁻¹ * W
noncomputable def rhsW (A : Weight n n) (W : Weight k n) (M : Weight k k) : Weight k n :=
  (2 : ℝ) • (filters W M * A - W)
noncomputable def rhsM (τ : ℝ) (A : Weight n n) (W : Weight k n) (M : Weight k k) :
    Weight k k :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)
def IsSolution (τ : ℝ) (A : Weight n n) (W : ℝ → Weight k n) (M : ℝ → Weight k k) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), (M t).PosDef ∧
    (∀ i j, HasDerivWithinAt (fun s => W s i j) (rhsW A (W t) (M t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => M s i j) (rhsM τ A (W t) (M t) i j) (Ici 0) t)
theorem isSolution_iff_product_derivatives (τ : ℝ) (A : Weight n n)
    (W : ℝ → Weight k n) (M : ℝ → Weight k k) :
    IsSolution τ A W M ↔ ∀ t ∈ Ici (0 : ℝ), (M t).PosDef ∧
      HasDerivWithinAt (fun s i j => W s i j) (fun i j => rhsW A (W t) (M t) i j) (Ici 0) t ∧
      HasDerivWithinAt (fun s i j => M s i j) (fun i j => rhsM τ A (W t) (M t) i j) (Ici 0) t := by
  simp only [IsSolution, hasDerivWithinAt_pi]
noncomputable def topSpace (A : Weight n n) (c : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ a : Ioi c, Module.End.eigenspace (Matrix.toLin' A) a.1
theorem topSpace_eq_iSup (A : Weight n n) (c : ℝ) :
    topSpace A c = ⨆ (a : ℝ) (_ : c < a), Module.End.eigenspace (Matrix.toLin' A) a :=
  iSup_subtype
def IsEquilibrium (τ : ℝ) (A : Weight n n) (s : State k n) : Prop :=
  s.2.PosDef ∧ rhsW A s.1 s.2 = 0 ∧ rhsM τ A s.1 s.2 = 0
def principalEquilibria (τ : ℝ) (A : Weight n n) (c : ℝ) : Set (State k n) :=
  {s | IsEquilibrium τ A s ∧
    filters s.1 s.2 * (filters s.1 s.2)ᵀ = 1 ∧
    Submodule.span ℝ (range fun i => filters s.1 s.2 i) = topSpace A c}
def ConvergesToPrincipalEquilibrium (τ : ℝ) (A : Weight n n) (c : ℝ)
    (W : ℝ → Weight k n) (M : ℝ → Weight k k) : Prop :=
  ∃ s ∈ principalEquilibria τ A c, Tendsto (fun t => (W t, M t)) atTop (𝓝 s)
def ForAlmostEverySolution (τ : ℝ) (A : Weight n n)
    (P : (ℝ → Weight k n) → (ℝ → Weight k k) → Prop) : Prop :=
  ∃ Z : Set (InitialCoordinates k n), volume Z = 0 ∧
    ∀ x ∉ Z, (symOf x.2).PosDef →
    ∀ (W : ℝ → Weight k n) (M : ℝ → Weight k k),
      IsSolution τ A W M → W 0 = Matrix.of x.1 → M 0 = symOf x.2 → P W M
def GlobalExistenceAndUniqueness (k : ℕ) (τ : ℝ) (A : Weight n n) : Prop :=
  ∀ x : InitialCoordinates k n, (symOf x.2).PosDef →
    ∃ (W : ℝ → Weight k n) (M : ℝ → Weight k k),
      IsSolution τ A W M ∧ W 0 = Matrix.of x.1 ∧ M 0 = symOf x.2 ∧
      ∀ (U : ℝ → Weight k n) (N : ℝ → Weight k k),
        IsSolution τ A U N → U 0 = Matrix.of x.1 → N 0 = symOf x.2 →
        ∀ t ∈ Ici (0 : ℝ), (U t, N t) = (W t, M t)
def StrictTimescaleConvergence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c)
def LeaderboardPointTarget : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Weight n n, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c)
end HebbianPCA
end
section
open scoped Matrix
namespace HebbianPCA
variable {k n : ℕ}
private theorem exists_positive_eigenvector_of_quadratic {H : Weight n n}
    (hH : H.IsHermitian) {x : Fin n → ℝ} (hx : 0 < star x ⬝ᵥ (H *ᵥ x)) :
    ∃ (v : Fin n → ℝ) (b : ℝ), 0 < b ∧ v ≠ 0 ∧ H *ᵥ v = b • v := by
  classical
  have hspectral : H = (hH.eigenvectorUnitary : Weight n n) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Weight n n)ᴴ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hpositive : ∃ i, 0 < hH.eigenvalues i := by
    by_contra hn
    have hdiag : (Matrix.diagonal (fun i => -hH.eigenvalues i)).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => neg_nonneg.mpr (le_of_not_gt (fun hi => hn ⟨i, hi⟩)))
    have hp := hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Weight n n)
    rw [← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul, ← hspectral] at hp
    have hnonpos := hp.2 x
    rw [Matrix.neg_mulVec, dotProduct_neg] at hnonpos
    exact (not_lt_of_ge (neg_nonneg.mp hnonpos)) hx
  obtain ⟨i, hi⟩ := hpositive
  exact ⟨_, hH.eigenvalues i, hi, hH.eigenvectorBasis.orthonormal.ne_zero i,
    hH.mulVec_eigenvectorBasis i⟩
theorem exists_positive_eigenvector_of_gram_sub (hkn : k < n) {A : Weight n n}
    (hA : A.PosDef) {q : ℝ} (hq : 0 < q) (G : Weight k n) :
    ∃ (v : Fin n → ℝ) (b : ℝ), 0 < b ∧ v ≠ 0 ∧
      (q • A - Gᵀ * G) *ᵥ v = b • v := by
  have hker : LinearMap.ker (Matrix.toLin' G) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_fin_fun] using hkn)
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hGx : G *ᵥ x = 0 := LinearMap.mem_ker.mp hxker
  have hscaled : (q • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have hgram := Matrix.isHermitian_transpose_mul_self G
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
  refine exists_positive_eigenvector_of_quadratic (hscaled.sub hgram) (x := x) ?_
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hGx, Matrix.mulVec_zero, sub_zero,
    Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  exact mul_pos hq (hA.2 x hxne)
theorem exists_positive_eigenmatrix_of_boundary_block (hkn : k < n) {A : Weight n n}
    (hA : A.PosDef) {q : ℝ} (hq : 0 < q) (G : Weight k n) {K : Weight k k}
    (hK : K.PosSemidef) (hKne : K ≠ 0) :
    ∃ (Δ : Weight k n) (c : ℝ), 0 < c ∧ Δ ≠ 0 ∧
      K * Δ * (q • A - Gᵀ * G) = c • Δ := by
  classical
  obtain ⟨u, a, hane, hune, hKu⟩ := hK.isHermitian.exists_eigenvector_of_ne_zero hKne
  have hapos : 0 < a := by
    have hquad := hK.2 u
    rw [hKu, dotProduct_smul, smul_eq_mul] at hquad
    have hnorm : 0 < star u ⬝ᵥ u := by
      simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight k k).PosDef).2 u hune
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hquad hnorm) (Ne.symm hane)
  obtain ⟨v, b, hbpos, hvne, hHv⟩ := exists_positive_eigenvector_of_gram_sub hkn hA hq G
  let H := q • A - Gᵀ * G
  change H *ᵥ v = b • v at hHv
  have hH : Hᵀ = H := by
    have hAtranspose : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    simp [H, hAtranspose, Matrix.transpose_mul, Matrix.transpose_smul]
  have hright : v ᵥ* H = b • v := by
    rw [← hH, Matrix.vecMul_transpose, hHv]
  have hmulLeft : K * Matrix.vecMulVec u v = Matrix.vecMulVec (K *ᵥ u) v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  have hmulRight (w : Fin k → ℝ) :
      Matrix.vecMulVec w v * H = Matrix.vecMulVec w (v ᵥ* H) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
      mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hune
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
  refine ⟨Matrix.vecMulVec u v, a * b, mul_pos hapos hbpos, ?_, ?_⟩
  · intro hzero
    exact mul_ne_zero hi hj (congrArg (fun M : Weight k n => M i j) hzero)
  · change K * Matrix.vecMulVec u v * H = (a * b) • Matrix.vecMulVec u v
    rw [hmulLeft, hmulRight, hKu, hright]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
theorem hasDerivAt_mul_apply {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c} {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) t) (i : Fin a) (j : Fin c) :
    HasDerivAt (fun s => (X s * Y s) i j) ((X' * Y t + X t * Y') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
noncomputable def originalTime (τ u : ℝ) : ℝ := τ * Real.log u
theorem originalTime_exp {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    originalTime τ (Real.exp (t / τ)) = t := by
  rw [originalTime, Real.log_exp, mul_comm τ, div_mul_cancel₀ _ hτ]
noncomputable def scaledInverse (τ : ℝ) (M : ℝ → Weight k k) (u : ℝ) : Weight k k :=
  u⁻¹ • (M (originalTime τ u))⁻¹
noncomputable def weightedFilters (τ : ℝ) (C : Weight n n) (W : ℝ → Weight k n)
    (M : ℝ → Weight k k) (u : ℝ) : Weight k n :=
  filters (W (originalTime τ u)) (M (originalTime τ u)) * C
private theorem hasDerivWithinAt_matrix_mul {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)
private theorem differentiableWithinAt_det {X : ℝ → Weight k k} {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, DifferentiableWithinAt ℝ (fun u => X u i j) s t) :
    DifferentiableWithinAt ℝ (fun u => (X u).det) s t := by
  simp only [Matrix.det_apply']
  refine DifferentiableWithinAt.sum fun σ _ => ?_
  exact (DifferentiableWithinAt.finset_prod fun i _ => hX (σ i) i).const_mul _
private theorem hasDerivWithinAt_matrix_inv {X : ℝ → Weight k k} {X' : Weight k k}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (huniq : UniqueDiffWithinAt ℝ s t)
    (hunit : ∀ u ∈ s, IsUnit (X u).det)
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (i j : Fin k) : HasDerivWithinAt (fun u => (X u)⁻¹ i j)
      ((-(X t)⁻¹ * X' * (X t)⁻¹) i j) s t := by
  have hdet := differentiableWithinAt_det fun i j => (hX i j).differentiableWithinAt
  have hadj (a b : Fin k) : DifferentiableWithinAt ℝ (fun u => (X u).adjugate a b) s t := by
    simp only [Matrix.adjugate_apply]
    apply differentiableWithinAt_det
    intro l m
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableWithinAt_const _
    · exact (hX l m).differentiableWithinAt
  have hd (a b : Fin k) : DifferentiableWithinAt ℝ (fun u => (X u)⁻¹ a b) s t := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hdet.inv (isUnit_iff_ne_zero.mp (hunit t ht))).mul (hadj a b)
  let Y' : Weight k k := Matrix.of fun a b => derivWithin (fun u => (X u)⁻¹ a b) s t
  have hY (a b : Fin k) : HasDerivWithinAt (fun u => (X u)⁻¹ a b) (Y' a b) s t :=
    (hd a b).hasDerivWithinAt
  have hzero : X' * (X t)⁻¹ + X t * Y' = 0 := by
    ext a b
    have hconst : HasDerivWithinAt (fun u => (X u * (X u)⁻¹) a b) 0 s t :=
      (hasDerivWithinAt_const t s ((1 : Weight k k) a b)).congr_of_mem
        (fun u hu => by rw [Matrix.mul_nonsing_inv _ (hunit u hu)]) ht
    exact ((hasDerivWithinAt_matrix_mul hX hY a b).derivWithin huniq).symm.trans
      (hconst.derivWithin huniq)
  have hvalue : Y' = -(X t)⁻¹ * X' * (X t)⁻¹ := by
    have hleft := congrArg (fun H : Weight k k => (X t)⁻¹ * H) hzero
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (hunit t ht), Matrix.one_mul] at hleft
    simpa only [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right hleft
  rw [← hvalue]
  exact hY i j
private theorem mapsTo_originalTime {τ : ℝ} (hτ : 0 ≤ τ) :
    MapsTo (originalTime τ) (Ici 1) (Ici 0) :=
  fun _ hu => mul_nonneg hτ (Real.log_nonneg hu)
theorem IsSolution.hasDerivWithinAt_compactification {τ : ℝ} (hτ : 0 < τ)
    {A C : Weight n n} (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M
    let G := weightedFilters τ C W M
    (∀ i j, HasDerivWithinAt (fun s => K s i j)
      ((-(K u * G u * (G u)ᵀ * K u)) i j) (Ici 1) u) ∧
    (∀ i j, HasDerivWithinAt (fun s => G s i j)
      ((K u * G u * ((2 * τ) • A - (G u)ᵀ * G u) + ((1 - 2 * τ) * u⁻¹) • G u) i j)
      (Ici 1) u) := by
  let X := W ∘ originalTime τ
  let L := M ∘ originalTime τ
  let N := (L u)⁻¹
  let F := N * X u
  let G := F * C
  let K := u⁻¹ • N
  let P := G * Gᵀ
  let dL := u⁻¹ • (P - L u)
  let dX := (2 * τ * u⁻¹) • (F * A - X u)
  let dN := -N * dL * N
  have htime := mapsTo_originalTime hτ.le
  have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
  have htime' : HasDerivWithinAt (originalTime τ) (τ * u⁻¹) (Ici 1) u :=
    ((Real.hasDerivAt_log hu0).const_mul τ).hasDerivWithinAt
  obtain ⟨hPos, hX', hL'⟩ := h (originalTime τ u) (htime hu)
  have hNs : Nᵀ = N := by simpa using hPos.inv.isHermitian.eq
  have hP : N * X u * A * (X u)ᵀ * N = P := by
    rw [← hC]
    simp only [P, G, F, Matrix.transpose_mul, hCs.eq, hNs, Matrix.mul_assoc]
  have hX (i : Fin k) (j : Fin n) : HasDerivWithinAt (fun s => X s i j) (dX i j) (Ici 1) u := by
    have hd := (hX' i j).scomp u htime' htime
    change HasDerivWithinAt (fun s => X s i j)
      (((τ * u⁻¹) • rhsW A (X u) (L u)) i j) (Ici 1) u at hd
    have hc : (τ * u⁻¹) * 2 = 2 * τ * u⁻¹ := by ac_rfl
    simpa only [rhsW, filters, dX, F, N, smul_smul, hc] using hd
  have hL (i j : Fin k) : HasDerivWithinAt (fun s => L s i j) (dL i j) (Ici 1) u := by
    have hd := (hL' i j).scomp u htime' htime
    change HasDerivWithinAt (fun s => L s i j)
      (((τ * u⁻¹) • rhsM τ A (X u) (L u)) i j) (Ici 1) u at hd
    have hc : (τ * u⁻¹) * τ⁻¹ = u⁻¹ := by
      rw [mul_comm τ, mul_assoc, mul_inv_cancel₀ hτ.ne', mul_one]
    simpa only [rhsM, dL, ← show N = (L u)⁻¹ from rfl, hP, smul_smul, hc] using hd
  have hN (i j : Fin k) : HasDerivWithinAt (fun s => (L s)⁻¹ i j) (dN i j) (Ici 1) u :=
    hasDerivWithinAt_matrix_inv hu (uniqueDiffOn_Ici 1 u hu)
      (fun s hs => (h (originalTime τ s) (htime hs)).1.det_pos.ne'.isUnit) hL i j
  have hN_mul : N * L u = 1 := Matrix.nonsing_inv_mul _ hPos.det_pos.ne'.isUnit
  have hN_value : dN = (-u⁻¹) • (N * P * N - N) := by
    simp only [dN, dL, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, hN_mul, Matrix.one_mul, neg_smul]
    module
  have hK_value : (-(u ^ 2)⁻¹) • N + u⁻¹ • dN = -(K * G * Gᵀ * K) := by
    rw [hN_value]
    simp only [K, P, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
      Matrix.mul_assoc, ← neg_smul, inv_pow, pow_two]
    module
  have hF_value : dN * X u + N * dX =
      (2 * τ) • (K * F * A) - K * P * F + ((1 - 2 * τ) * u⁻¹) • F := by
    rw [hN_value]
    simp only [dX, K, F, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, smul_smul, mul_assoc]
    module
  have hAC : A * C = C * A := by rw [← hC, Matrix.mul_assoc]
  have hG_value : (dN * X u + N * dX) * C =
      K * G * ((2 * τ) • A - Gᵀ * G) + ((1 - 2 * τ) * u⁻¹) • G := by
    rw [hF_value]
    simp only [P, G, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_assoc, hAC]
  constructor
  · intro i j
    change HasDerivWithinAt (fun s => (s⁻¹ • (L s)⁻¹ : Weight k k) i j)
      ((-(K * G * Gᵀ * K)) i j) (Ici 1) u
    rw [← hK_value]
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (hasDerivWithinAt_inv hu0 _).mul (hN i j)
  · intro i j
    change HasDerivWithinAt (fun s => ((L s)⁻¹ * X s * C) i j)
      ((K * G * ((2 * τ) • A - Gᵀ * G) + ((1 - 2 * τ) * u⁻¹) • G) i j) (Ici 1) u
    rw [← hG_value]
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivWithinAt_matrix_mul (Y' := (0 : Weight n n)) (hasDerivWithinAt_matrix_mul hN hX)
        (fun i j => hasDerivWithinAt_const u (Ici 1) (C i j)) i j
theorem hasDerivWithinAt_reciprocalTime {u : ℝ} (hu : 1 ≤ u) :
    HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(u⁻¹) ^ 2) (Ici 1) u := by
  simpa only [inv_pow] using hasDerivWithinAt_inv (lt_of_lt_of_le zero_lt_one hu).ne' (Ici 1)
theorem covariance_sqrt_factor {A : Weight n n} (hA : A.PosSemidef) :
    hA.sqrt.IsSymm ∧ hA.sqrt * hA.sqrt = A := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.posSemidef_sqrt.1.eq
  · simpa only [pow_two] using hA.sq_sqrt
theorem IsSolution.scaledInverse_isSymm {τ : ℝ} (hτ : 0 ≤ τ) {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) : (scaledInverse τ M u).IsSymm := by
  have hM := (h (originalTime τ u) (mapsTo_originalTime hτ hu)).1
  have hInv : ((M (originalTime τ u))⁻¹).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  exact hInv.smul _
theorem IsSolution.scaledInverse_posDef {τ : ℝ} (hτ : 0 ≤ τ) {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) : (scaledInverse τ M u).PosDef := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (h.scaledInverse_isSymm hτ hu).eq
  · intro v hv
    have hM := (h (originalTime τ u) (mapsTo_originalTime hτ hu)).1
    simp only [scaledInverse, Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hu)) (hM.inv.2 v hv)
private theorem scaledInverse_gram {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    K * G * Gᵀ * K = (K * G) * (K * G)ᵀ := by
  rw [Matrix.transpose_mul, hK.eq, Matrix.mul_assoc (K * G) Gᵀ K]
theorem scaledInverse_gram_posSemidef {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    (K * G * Gᵀ * K).PosSemidef := by
  rw [scaledInverse_gram hK G]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (K * G)
theorem trace_scaledInverse_rhs {K : Weight k k} (hK : K.IsSymm) (G : Weight k n) :
    Matrix.trace (-(K * G * Gᵀ * K)) = -∑ i, ∑ j, ((K * G) i j) ^ 2 := by
  rw [Matrix.trace_neg, scaledInverse_gram hK G]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
theorem IsSolution.hasDerivWithinAt_trace_scaledInverse {τ : ℝ} (hτ : 0 < τ)
    {A C : Weight n n} (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M
    let G := weightedFilters τ C W M
    HasDerivWithinAt (fun s => Matrix.trace (K s)) (-∑ i, ∑ j, ((K u * G u) i j) ^ 2)
      (Ici 1) u := by
  dsimp only
  rw [← trace_scaledInverse_rhs (h.scaledInverse_isSymm hτ.le hu) (weightedFilters τ C W M u)]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (h.hasDerivWithinAt_compactification hτ hC hCs hu).1 i i
private theorem hasDerivWithinAt_quadratic {K : ℝ → Weight k k} {J : Weight k k}
    {s : Set ℝ} {t : ℝ} (hK : ∀ i j, HasDerivWithinAt (fun u => K u i j) (J i j) s t)
    (v : Fin k → ℝ) :
    HasDerivWithinAt (fun u => dotProduct v (K u *ᵥ v)) (dotProduct v (J *ᵥ v)) s t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ => (hK i j).mul_const (v j)).const_mul (v i)
theorem IsSolution.scaledInverse_decreasing {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {u₁ u₂ : ℝ} (h₁ : 1 ≤ u₁) (h₁₂ : u₁ ≤ u₂) :
    (scaledInverse τ M u₁ - scaledInverse τ M u₂).PosSemidef := by
  let K := scaledInverse τ M
  let G := weightedFilters τ hA.sqrt W M
  obtain ⟨hCs, hC⟩ := covariance_sqrt_factor hA
  have hK (u : ℝ) (hu : 1 ≤ u) : (K u).IsSymm := h.scaledInverse_isSymm hτ.le hu
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((hK u₁ h₁).sub (hK u₂ (h₁.trans h₁₂))).eq
  · intro v
    let f := fun u => dotProduct v (K u *ᵥ v)
    let f' := fun u => dotProduct v ((-(K u * G u * (G u)ᵀ * K u)) *ᵥ v)
    have hd (u : ℝ) (hu : u ∈ Ici (1 : ℝ)) : HasDerivWithinAt f (f' u) (Ici 1) u :=
      hasDerivWithinAt_quadratic (h.hasDerivWithinAt_compactification hτ hC hCs hu).1 v
    have hn (u : ℝ) (hu : u ∈ Ici (1 : ℝ)) : f' u ≤ 0 := by
      simpa only [f', Matrix.neg_mulVec, dotProduct_neg, star_trivial] using
        neg_nonpos.mpr ((scaledInverse_gram_posSemidef (hK u hu) (G u)).2 v)
    have ha : AntitoneOn f (Ici 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
      (fun u hu => hn u (interior_subset hu))
    simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial, f, K] using
      ha h₁ (h₁.trans h₁₂) h₁₂
private theorem entry_from_quadratic {K : Weight k k} (hK : K.IsSymm) (i j : Fin k) :
    let e : Fin k → Fin k → ℝ := fun a => Pi.single a 1
    let Q : (Fin k → ℝ) → ℝ := fun v => dotProduct v (K *ᵥ v)
    K i j = (Q (e i + e j) - Q (e i) - Q (e j)) / 2 := by
  have hji : K j i = K i j := congrArg (fun X : Weight k k => X i j) hK.eq
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.transpose_apply, hji]
  ring
theorem IsSolution.scaledInverse_tendsto {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ Klimit : Weight k k, Klimit.PosSemidef ∧ Tendsto (scaledInverse τ M) atTop (𝓝 Klimit) ∧
      ∀ u : ℝ, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef := by
  let K := scaledInverse τ M
  let Q (v : Fin k → ℝ) (u : ℝ) := dotProduct v (K u *ᵥ v)
  let Q₁ (v : Fin k → ℝ) (u : ℝ) := Q v (max 1 u)
  let Qlimit (v : Fin k → ℝ) := ⨅ u : ℝ, Q₁ v u
  have hQ_le (v : Fin k → ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Q v b ≤ Q v a := by
    simpa only [Q, K, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
      (h.scaledInverse_decreasing hτ hA ha hab).2 v
  have hQ_nonneg (v : Fin k → ℝ) {u : ℝ} (hu : 1 ≤ u) : 0 ≤ Q v u := by
    simpa only [Q, K, star_trivial] using (h.scaledInverse_posDef hτ.le hu).posSemidef.2 v
  have hQ_limit (v : Fin k → ℝ) : Tendsto (Q v) atTop (𝓝 (Qlimit v)) := by
    have ha : Antitone (Q₁ v) := fun a b hab =>
      hQ_le v (le_max_left 1 a) (max_le_max le_rfl hab)
    have hb : BddBelow (range (Q₁ v)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hQ_nonneg v (le_max_left 1 u)
    refine (tendsto_atTop_ciInf ha hb).congr' ?_
    exact (eventually_ge_atTop (1 : ℝ)).mono fun u hu => by simp only [Q₁, max_eq_right hu]
  let e : Fin k → Fin k → ℝ := fun i => Pi.single i 1
  let Klimit : Weight k k := Matrix.of fun i j =>
    (Qlimit (e i + e j) - Qlimit (e i) - Qlimit (e j)) / 2
  have hentry (i j : Fin k) : Tendsto (fun u => K u i j) atTop (𝓝 (Klimit i j)) := by
    refine ((((hQ_limit (e i + e j)).sub (hQ_limit (e i))).sub (hQ_limit (e j))).div_const 2).congr' ?_
    exact (eventually_ge_atTop (1 : ℝ)).mono fun u hu =>
      (entry_from_quadratic (h.scaledInverse_isSymm hτ.le hu) i j).symm
  have hK_limit : Tendsto K atTop (𝓝 Klimit) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hentry i)
  have hKlimit_symm : Klimit.IsSymm := by
    ext i j
    have hev : (fun u => K u j i) =ᶠ[atTop] (fun u => K u i j) :=
      (eventually_ge_atTop (1 : ℝ)).mono fun u hu =>
        congrArg (fun X : Weight k k => X i j) (h.scaledInverse_isSymm hτ.le hu).eq
    exact tendsto_nhds_unique ((hentry j i).congr' hev) (hentry i j)
  have hquad_limit (v : Fin k → ℝ) :
      Tendsto (Q v) atTop (𝓝 (dotProduct v (Klimit *ᵥ v))) := by
    have hc : Continuous (fun X : Weight k k => dotProduct v (X *ᵥ v)) :=
      continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (hc.tendsto Klimit).comp hK_limit
  refine ⟨Klimit, ⟨?_, ?_⟩, hK_limit, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hKlimit_symm.eq
  · intro v
    simpa only [star_trivial] using ge_of_tendsto (hquad_limit v)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hu => hQ_nonneg v hu)
  · intro u hu
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((h.scaledInverse_isSymm hτ.le hu).sub hKlimit_symm).eq
    · intro v
      have hle := le_of_tendsto (hquad_limit v)
        ((eventually_ge_atTop u).mono fun _ hx => hQ_le v hu hx)
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, K, Q] using hle
end HebbianPCA
end
section
open Set
namespace HebbianPCA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem flow_pair_remainder {a b : ℝ} {f : E → E} (D : E →L[ℝ] E)
    {s : Set E} {K : NNReal} (hK : LipschitzOnWith K f s)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ p ∈ s, ∀ q ∈ s, ‖f p - f q - D (p-q)‖ ≤ ε * ‖p-q‖)
    {x y z : ℝ → E} (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hz : ContinuousOn z (Icc a b))
    (dx : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (dy : ∀ t ∈ Ico a b, HasDerivWithinAt y (f (y t)) (Ici t) t)
    (dz : ∀ t ∈ Ico a b, HasDerivWithinAt z (D (z t)) (Ici t) t)
    (xs : ∀ t ∈ Ico a b, x t ∈ s) (ys : ∀ t ∈ Ico a b, y t ∈ s)
    (h₀ : z a = x a - y a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖x t - y t - z t‖ ≤ gronwallBound 0 ‖D‖
      (ε * (‖x a - y a‖ * Real.exp (K * (b-a)))) (t-a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le ((hx.sub hy).sub hz)
    (fun u hu => ((dx u hu).sub (dy u hu)).sub (dz u hu)) (by simp [h₀]) _ t ht
  intro u hu
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => s)
    (fun _ _ => hK) hx dx xs hy dy ys (le_refl _) u ⟨hu.1, hu.2.le⟩
  simp only [dist_eq_norm] at h
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hu.2.le a) K.coe_nonneg)
  have hd := h.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hid : f (x u) - f (y u) - D (z u) =
      D (x u - y u - z u) + (f (x u) - f (y u) - D (x u - y u)) := by
    rw [map_sub D (x u - y u)]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add (D.le_opNorm _)
    ((hr _ (xs u hu) _ (ys u hu)).trans (mul_le_mul_of_nonneg_left hd hε)))
open Filter Asymptotics
open scoped Topology
theorem hasStrictFDerivAt_timeMap {a b : ℝ} (hab : a ≤ b) {p : E} {f : E → E}
    {D : E →L[ℝ] E} (hf : HasStrictFDerivAt f D p)
    (X : E → ℝ → E) (L : ℝ → E →L[ℝ] E)
    (h₀ : ∀ v, X v a = v) (l₀ : L a = ContinuousLinearMap.id ℝ E)
    (hc : ∀ᶠ v in 𝓝 p, ContinuousOn (X v) (Icc a b) ∧
      ∀ t ∈ Ico a b, HasDerivWithinAt (X v) (f (X v t)) (Ici t) t)
    (htrap : ∀ s ∈ 𝓝 p, ∀ᶠ v in 𝓝 p, ∀ t ∈ Ico a b, X v t ∈ s)
    (lc : ∀ v, ContinuousOn (fun t => L t v) (Icc a b))
    (ld : ∀ v t, t ∈ Ico a b →
      HasDerivWithinAt (fun u => L u v) (D (L t v)) (Ici t) t) :
    HasStrictFDerivAt (fun v => X v b) (L b) p := by
  obtain ⟨K,S,hS,hK⟩ := hf.exists_lipschitzOnWith
  let H := gronwallBound 0 ‖D‖ (Real.exp (K * (b-a))) (b-a)
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hcpos
  let ε := c / (|H| + 1)
  have hden : 0 < |H| + 1 := by positivity
  have hε : 0 < ε := div_pos hcpos hden
  obtain ⟨B,hB,hp,hr⟩ := exists_nhds_square (hf.isLittleO.bound hε)
  have hdom := hc.and (htrap (S ∩ B) (inter_mem hS (hB.mem_nhds hp)))
  rw [nhds_prod_eq]
  filter_upwards [hdom.prod_mk hdom] with w hw
  obtain ⟨x,y⟩ := w
  obtain ⟨⟨⟨cx,dx⟩,sx⟩,⟨⟨cy,dy⟩,sy⟩⟩ := hw
  have h := flow_pair_remainder D (hK.mono inter_subset_left) hε.le
    (fun x hx y hy => hr (mk_mem_prod hx.2 hy.2)) cx cy (lc (x-y))
    dx dy (ld (x-y)) sx sy (by simp [l₀,h₀]) (t := b) ⟨hab, le_rfl⟩
  change ‖X x b - X y b - L b (x-y)‖ ≤ c * ‖x-y‖
  rw [h₀, h₀] at h
  apply h.trans
  have hscale : gronwallBound 0 ‖D‖
      (ε * (‖x-y‖ * Real.exp (K * (b-a)))) (b-a) = ε * H * ‖x-y‖ := by
    dsimp [H,gronwallBound]
    split <;> ring
  rw [hscale]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ε * H ≤ ε * (|H| + 1) := mul_le_mul_of_nonneg_left
         ((le_abs_self _).trans (by linarith)) hε.le
       _ = c := div_mul_cancel₀ _ hden.ne'
theorem timeMap_derivative_eq_exp [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    {p : E} {f : E → E} {D : E →L[ℝ] E} (hf : HasStrictFDerivAt f D p)
    (X : E → ℝ → E) (h₀ : ∀ v, X v 0 = v)
    (hstat : ∀ t ∈ Icc 0 T, X p t = p)
    (hjoint : ∀ t ∈ Icc 0 T, ContinuousAt (fun w : E × ℝ => X w.1 w.2) (p,t))
    (hsol : ∀ᶠ v in 𝓝 p, ContinuousOn (X v) (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (X v) (f (X v t)) (Ici t) t) :
    HasStrictFDerivAt (fun v => X v T) (NormedSpace.exp ℝ (T • D)) p := by
  have hd (v : E) (t : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • D) v)
      (D (NormedSpace.exp ℝ (t • D) v)) t := by
    simpa using (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t v)
  apply hasStrictFDerivAt_timeMap hT hf X (fun t => NormedSpace.exp ℝ (t • D)) h₀
    (by simp [NormedSpace.exp_zero]; rfl) hsol
  · intro S hS
    have h := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun v t => X v t ∈ S) (x₀ := p) (K := Icc 0 T) (fun t ht => by
        apply (hjoint t ht).tendsto
        simpa [hstat t ht] using hS)
    exact h.mono fun v hv t ht => hv t ⟨ht.1, ht.2.le⟩
  · exact fun v t _ => (hd v t).continuousAt.continuousWithinAt
  · exact fun v t _ => (hd v t).hasDerivWithinAt
end HebbianPCA
end
section
open scoped Matrix Topology
open Filter Set
namespace HebbianPCA
variable {k n : ℕ}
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
end HebbianPCA
end
section
open scoped Matrix
namespace HebbianPCA
variable {k n : ℕ}
theorem boundary_block_diagonal_coordinates {K : Weight k k} {H : Weight n n}
    (hK : K.IsHermitian) (hH : H.IsHermitian) :
    ∃ (P : Weight k k) (Q : Weight n n), Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ (Y : Weight k n) i j,
        (Pᵀ * (K * Y * H) * Q) i j =
          (hK.eigenvalues i * hH.eigenvalues j) * (Pᵀ * Y * Q) i j := by
  let P : Weight k k := hK.eigenvectorUnitary
  let Q : Weight n n := hH.eigenvectorUnitary
  have frame {m : ℕ} {B : Weight m m} (hB : B.IsHermitian) :
      let U : Weight m m := hB.eigenvectorUnitary
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    simp only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact ⟨unitary.coe_star_mul_self _,unitary.coe_mul_star_self _,
      by simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using hB.spectral_theorem⟩
  obtain ⟨hP,hPt,hPK⟩ := frame hK
  obtain ⟨hQ,hQt,hQH⟩ := frame hH
  change Pᵀ * P = 1 at hP
  change Qᵀ * Q = 1 at hQ
  have hL : Pᵀ * K = Matrix.diagonal hK.eigenvalues * Pᵀ := by
    calc Pᵀ * K = Pᵀ * (P * Matrix.diagonal hK.eigenvalues * Pᵀ) :=
           congrArg (Pᵀ * ·) hPK
         _ = _ := by simp only [← Matrix.mul_assoc,hP,Matrix.one_mul]
  have hR : H * Q = Q * Matrix.diagonal hH.eigenvalues := by
    calc H * Q = (Q * Matrix.diagonal hH.eigenvalues * Qᵀ) * Q :=
           congrArg (· * Q) hQH
         _ = _ := by simp only [Matrix.mul_assoc,hQ,Matrix.mul_one]
  refine ⟨P,Q,hP,hPt,hQ,hQt,?_⟩
  intro Y i j
  have hid : Pᵀ * (K * Y * H) * Q =
      Matrix.diagonal hK.eigenvalues * (Pᵀ * Y * Q) * Matrix.diagonal hH.eigenvalues := by
    calc Pᵀ * (K * Y * H) * Q = (Pᵀ * K) * Y * (H * Q) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hL,hR]; simp only [Matrix.mul_assoc]
  rw [hid,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring
theorem boundaryField_fderiv_apply (q : ℝ) (A : Weight n n) (p v : ExtendedCoordinates k n)
    (hμ : p.2 = 0) (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    let K := symOf p.1.2
    let G := Matrix.of p.1.1
    let Y := Matrix.of v.1.1
    fderiv ℝ (extendedField q A) p v =
      (((symOf v.1.2 * G + K * Y) * (q • A - Gᵀ * G) + ((1-q)*v.2) • G,0),0) := by
  let X (s : ℝ) := p + s • v
  let B (s : ℝ) : Weight k k := symOf (X s).1.2
  let F (s : ℝ) : Weight k n := Matrix.of (X s).1.1
  let Z := symOf v.1.2
  let Y := Matrix.of v.1.1
  have hx : X 0 = p := by simp [X]
  have dx : HasDerivAt X v 0 := by simpa [X] using
    (((hasDerivAt_id (0:ℝ)).smul_const v).const_add p)
  have dm : HasDerivAt (fun s => (X s).2) v.2 0 := by
    simpa [X] using ((hasDerivAt_mul_const (x := (0:ℝ)) v.2).const_add p.2)
  have dB (i j : Fin k) : HasDerivAt (fun s => B s i j) (Z i j) 0 := by
    have h (a : UpperTriangular k) : HasDerivAt (fun s => (X s).1.2 a) (v.1.2 a) 0 := by
      simpa [X] using ((hasDerivAt_mul_const (x := (0:ℝ)) (v.1.2 a)).const_add (p.1.2 a))
    by_cases hij : i ≤ j <;> simp only [B,Z,symOf,Matrix.of_apply,hij,dite_true,dite_false] <;> apply h
  have dF (i j) : HasDerivAt (fun s => F s i j) (Y i j) 0 := by
    simpa [X,F,Y] using ((hasDerivAt_mul_const (x := (0:ℝ)) (v.1.1 i j)).const_add (p.1.1 i j))
  have hz : B 0 * F 0 = 0 := by simpa only [B,F,hx] using hKG
  have hzt : (F 0)ᵀ * B 0 = 0 := by
    simpa only [Matrix.transpose_mul,(symOf_isSymm (X 0).1.2).eq, Matrix.transpose_zero,B] using
      congrArg Matrix.transpose hz
  have dBF := hasDerivAt_mul_apply dB dF
  have dFTB := hasDerivAt_mul_apply (X := fun s => (F s)ᵀ) (X' := Yᵀ) (fun i j => dF j i) dB
  have dGram := hasDerivAt_mul_apply (X := fun s => (F s)ᵀ) (X' := Yᵀ) (fun i j => dF j i) dF
  have dH (i j) : HasDerivAt (fun s => (q • A - (F s)ᵀ * F s) i j)
      ((-(Yᵀ * F 0 + (F 0)ᵀ * Y)) i j) 0 := by
    simpa only [Matrix.sub_apply, Matrix.neg_apply,zero_sub] using
      (hasDerivAt_const (0:ℝ) ((q • A) i j)).sub (dGram i j)
  have dm0 : (X 0).2 = 0 := hx ▸ hμ
  have dg (i j) := (hasDerivAt_mul_apply dBF dH i j).add
    (((dm.const_mul (1-q)).mul (dF i j)))
  have dk (i j) := (hasDerivAt_mul_apply dBF dFTB i j).neg
  have dd := (dm.mul dm).neg
  have hd := ((contDiff_extendedField (k := k) q A).differentiable le_rfl (X 0)).hasFDerivAt.comp_hasDerivAt 0 dx
  rw [hx] at hd
  apply hd.unique
  apply HasDerivAt.prodMk
  · apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      simpa only [hz,Matrix.zero_mul,add_zero,dm0,mul_zero,zero_mul,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,extendedField,Function.comp_apply,B,F,Z,Y,hx,hKG,hμ,
        Matrix.zero_apply] using dg i j
    · apply hasDerivAt_pi.mpr
      intro ij
      simpa only [hz,hzt,Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.zero_apply,neg_zero,
        ← Matrix.mul_assoc,Matrix.neg_apply,extendedField,Function.comp_apply,B,F] using dk ij.1.1 ij.1.2
  · simpa only [dm0,mul_zero,zero_mul,add_zero,neg_zero,extendedField,Function.comp_apply] using dd
section Triangular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private theorem exp_orbit_derivative (D : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • D) v)
      (D (NormedSpace.exp ℝ (t • D) v)) t := by
  simpa using (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t v)
theorem eigenfunctional_exp_apply (D : E →L[ℝ] E) (l : E →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ v, l (D v) = a * l v) (v : E) (t : ℝ) :
    l (NormedSpace.exp ℝ (t • D) v) = Real.exp (t*a) * l v := by
  let y (s : ℝ) := l (NormedSpace.exp ℝ (s • D) v)
  have dy (s : ℝ) : HasDerivAt y (a * y s) s := by
    simpa only [y,h] using l.hasFDerivAt.comp_hasDerivAt s (exp_orbit_derivative D v s)
  have de (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u*a)))
      (Real.exp (-(s*a)) * -a) s := by
    simpa using ((hasDerivAt_mul_const (x := s) a).neg.exp)
  have dz (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u*a)) * y u) 0 s := by
    convert (de s).mul (dy s) using 1
    ring
  have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
  simp only [zero_mul,neg_zero,Real.exp_zero,one_mul,y,zero_smul,NormedSpace.exp_zero,
    ContinuousLinearMap.one_apply,Real.exp_neg] at eq
  calc _ = Real.exp (t*a) * ((Real.exp (t*a))⁻¹ *
        l (NormedSpace.exp ℝ (t • D) v)) := by rw [← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
       _ = _ := by rw [eq]
theorem triangular_exp_coordinate (D : E →L[ℝ] E) (l b : E →L[ℝ] ℝ) (a : ℝ)
    (hl : ∀ v, l (D v) = a * l v + b v) (hb : ∀ v, b (D v) = 0) (v : E) (t : ℝ) :
    l (NormedSpace.exp ℝ (t • D) v) = Real.exp (t*a) * l v +
      (if a = 0 then t else (Real.exp (t*a)-1)/a) * b v := by
  have bfix (s : ℝ) : b (NormedSpace.exp ℝ (s • D) v) = b v := by
    simpa using eigenfunctional_exp_apply D b 0 (by simpa using hb) v s
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero,Real.exp_zero,one_mul,if_true]
    let y (s : ℝ) := l (NormedSpace.exp ℝ (s • D) v)
    have dy (s : ℝ) : HasDerivAt y (b v) s := by
      simpa only [y,hl,zero_mul,zero_add,bfix] using l.hasFDerivAt.comp_hasDerivAt s (exp_orbit_derivative D v s)
    have dz (s : ℝ) : HasDerivAt (fun u : ℝ => y u - u * b v) 0 s := by
      simpa using (dy s).sub (hasDerivAt_mul_const (x := s) (b v))
    have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
    simpa only [sub_eq_iff_eq_add,zero_mul,sub_zero,y,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply] using eq
  · simp only [ha,if_false]
    let z := l + a⁻¹ • b
    have hz (w : E) : z (D w) = a * z w := by
      simp only [z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hl,hb]
      field_simp
      ring
    have eq := eigenfunctional_exp_apply D z a hz v t
    simp only [z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,bfix] at eq
    rw [div_eq_mul_inv]
    linarith only [eq]
end Triangular
end HebbianPCA
end
section
namespace HebbianPCA
variable {C S U : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]
theorem triangular_timeMap_cone (L : ((C × S) × U) →L[ℝ] ((C × S) × U)) {b : ℝ}
    (hb : 1 < b) (hc : ∀ x, (L x).1.1 = x.1.1)
    (hs : ∀ (s : S) (u : U), ‖(L ((0,s),u)).1.2‖ ≤ ‖s‖)
    (hu : ∀ (s : S) (u : U), b * ‖u‖ ≤ ‖(L ((0,s),u)).2‖) :
    ∃ e : ((C × S) × U) ≃L[ℝ] ((C × S) × U), ∃ a d : ℝ, a < d ∧ 1 < d ∧
      ∀ v : (C × S) × U, ‖v.1‖ ≤ ‖v.2‖ →
        ‖(e (L (e.symm v))).1‖ ≤ a * ‖v.2‖ ∧ d * ‖v.2‖ ≤ ‖(e (L (e.symm v))).2‖ := by
  let ε := (b-1)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let r := ε / (‖L‖ + 1)
  have hden : 0 < ‖L‖ + 1 := by positivity
  have hr : 0 < r := div_pos hε hden
  have hsmall : ‖L‖ * r ≤ ε := by
    dsimp [r]
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith only [hε]
  let scaling := LinearEquiv.smulOfNeZero ℝ C r hr.ne'
  let unscale : ((C × S) × U) ≃L[ℝ] ((C × S) × U) :=
    ((scaling.prodCongr (LinearEquiv.refl ℝ S)).prodCongr (LinearEquiv.refl ℝ U)).toContinuousLinearEquiv
  refine ⟨unscale.symm,1+ε,b-ε,by dsimp [ε]; linarith,by dsimp [ε]; linarith,?_⟩
  rintro ⟨⟨c,s⟩,u⟩ hcone
  have hcu := (norm_fst_le (c,s)).trans hcone
  have hsu := (norm_snd_le (c,s)).trans hcone
  let w : (C × S) × U := ((r • c,0),0)
  have hw : ‖w‖ = r * ‖c‖ := by
    simp [w,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_nonneg hr.le (norm_nonneg c)]
  have herr : ‖L w‖ ≤ ε * ‖u‖ := calc
    _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
    _ = (‖L‖ * r) * ‖c‖ := by rw [hw,mul_assoc]
    _ ≤ ε * ‖u‖ := mul_le_mul hsmall hcu (norm_nonneg _) hε.le
  let z := L ((0,s),u)
  have hc' : (unscale.symm (L (unscale ((c,s),u)))).1.1 = c := by
    change scaling.symm ((L (unscale ((c,s),u))).1.1) = c
    rw [hc]
    exact scaling.symm_apply_apply c
  have hsplit : L (unscale ((c,s),u)) = L w + z := by
    rw [← show L (w + ((0,s),u)) = L w + z from L.map_add _ _]
    congr 1
    simp [w,unscale,scaling,LinearEquiv.smulOfNeZero_apply]
  have hs' : ‖(L (unscale ((c,s),u))).1.2‖ ≤ ε * ‖u‖ + ‖u‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      (((norm_snd_le (L w).1).trans (norm_fst_le _)).trans herr) ((hs s u).trans hsu))
  have hu' := norm_sub_norm_le z.2 (L (unscale ((c,s),u))).2
  have herr' : ‖z.2 - (L (unscale ((c,s),u))).2‖ ≤ ε * ‖u‖ := by
    rw [hsplit]
    change ‖z.2 - ((L w).2 + z.2)‖ ≤ _
    simpa using (norm_snd_le (L w)).trans herr
  constructor
  · change max ‖(unscale.symm (L (unscale ((c,s),u)))).1.1‖ ‖(L (unscale ((c,s),u))).1.2‖ ≤ _
    rw [hc']
    apply max_le
    · exact hcu.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    · linarith
  · change (b-ε) * ‖u‖ ≤ ‖(L (unscale ((c,s),u))).2‖
    have h := hu s u
    change b * ‖u‖ ≤ ‖z.2‖ at h
    linarith
omit [FiniteDimensional ℝ C] in
private theorem fixed_projection_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : E →L[ℝ] E) (P : E →L[ℝ] C) (hP : ∀ w, P (D w) = 0) (w : E) (t : ℝ) :
    P (NormedSpace.exp ℝ (t • D) w) = P w := by
  have dX (s : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • D) w)
      (D (NormedSpace.exp ℝ (s • D) w)) s := by
    simpa using (hasDerivAt_exp_smul_const' D s).clm_apply (hasDerivAt_const s w)
  have dz (s : ℝ) : HasDerivAt (fun u : ℝ => P (NormedSpace.exp ℝ (u • D) w)) 0 s := by
    simpa only [hP] using P.hasFDerivAt.comp_hasDerivAt s (dX s)
  simpa using is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
omit [FiniteDimensional ℝ C] in
private theorem diagonal_on_kernel_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : E →L[ℝ] E) (P : E →L[ℝ] C) (hP : ∀ w, P (D w) = 0)
    (l : E →L[ℝ] ℝ) (a : ℝ) (h : ∀ w, P w = 0 → l (D w) = a * l w)
    (w : E) (hw : P w = 0) (t : ℝ) :
    l (NormedSpace.exp ℝ (t • D) w) = Real.exp (t*a) * l w := by
  let b := l.comp D - a • l
  have hb (v : E) (hv : P v = 0) : b v = 0 := by simp [b,h v hv]
  have eq := triangular_exp_coordinate D l b a (fun v => by simp [b]) (fun v => hb _ (hP v)) w t
  simpa only [hb w hw,mul_zero,add_zero] using eq
theorem cone_of_diagonal_generator {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (D : ((C × (I → ℝ)) × (J → ℝ)) →L[ℝ] ((C × (I → ℝ)) × (J → ℝ)))
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, a i ≤ 0) (hb : ∀ j, 0 < b j)
    (hc : ∀ w, (D w).1.1 = 0)
    (hs : ∀ w, w.1.1 = 0 → ∀ i, (D w).1.2 i = a i * w.1.2 i)
    (hu : ∀ w, w.1.1 = 0 → ∀ j, (D w).2 j = b j * w.2 j) {t : ℝ} (ht : 0 < t) :
    let L := NormedSpace.exp ℝ (t • D)
    ∃ e : ((C × (I → ℝ)) × (J → ℝ)) ≃L[ℝ] ((C × (I → ℝ)) × (J → ℝ)),
      ∃ d h : ℝ, d < h ∧ 1 < h ∧ ∀ v : (C × (I → ℝ)) × (J → ℝ), ‖v.1‖ ≤ ‖v.2‖ →
        ‖(e (L (e.symm v))).1‖ ≤ d * ‖v.2‖ ∧ h * ‖v.2‖ ≤ ‖(e (L (e.symm v))).2‖ := by
  classical
  let P := (ContinuousLinearMap.fst ℝ C (I → ℝ)).comp (ContinuousLinearMap.fst ℝ (C × (I → ℝ)) (J → ℝ))
  obtain ⟨j₀,_,hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  let r := Real.exp (t*b j₀)
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos ht (hb _))
  apply triangular_timeMap_cone _ hr (fun w => fixed_projection_exp D P hc w t)
  · intro s u
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ C (I → ℝ)).comp (ContinuousLinearMap.fst ℝ _ (J → ℝ)))
    have eq := diagonal_on_kernel_exp D P hc l (a i) (fun w hw => hs w hw i) ((0,s),u) rfl t
    change (NormedSpace.exp ℝ (t • D) ((0,s),u)).1.2 i = Real.exp (t*a i) * s i at eq
    rw [eq,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.le (ha i)))).trans (norm_le_pi_norm s i)
  · intro s u
    rw [← norm_smul_of_nonneg (le_trans zero_le_one hr.le) u]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (C × (I → ℝ)) (J → ℝ))
    have eq := diagonal_on_kernel_exp D P hc l (b j) (fun w hw => hu w hw j) ((0,s),u) rfl t
    change (NormedSpace.exp ℝ (t • D) ((0,s),u)).2 j = Real.exp (t*b j) * u j at eq
    apply le_trans _ (norm_le_pi_norm _ j)
    rw [eq]
    change ‖r * u j‖ ≤ _
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hmin _ (Finset.mem_univ _)) ht.le)) (norm_nonneg _)
end HebbianPCA
end
section
open scoped Matrix
namespace HebbianPCA
variable {k n : ℕ}
private noncomputable def frameEquiv (P : Weight k k) (Q : Weight n n)
    (hP : Pᵀ * P = 1) (hPt : P * Pᵀ = 1) (hQ : Qᵀ * Q = 1) (hQt : Q * Qᵀ = 1) :
    (Fin k → Fin n → ℝ) ≃ₗ[ℝ] (Fin k × Fin n → ℝ) where
  toFun y i := (Pᵀ * Matrix.of y * Q) i.1 i.2
  invFun y := P * Matrix.of (fun i j => y (i,j)) * Qᵀ
  left_inv y := by
    change P * (Pᵀ * Matrix.of y * Q) * Qᵀ = Matrix.of y
    calc _ = (P * Pᵀ) * Matrix.of y * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hPt,hQt,Matrix.one_mul,Matrix.mul_one]
  right_inv y := by
    funext ⟨i,j⟩
    let Y : Weight k n := Matrix.of fun i j => y (i,j)
    change (Pᵀ * (P * Y * Qᵀ) * Q) i j = Y i j
    have h : Pᵀ * (P * Y * Qᵀ) * Q = (Pᵀ * P) * Y * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    rw [h,hP,hQ,Matrix.one_mul,Matrix.mul_one]
  map_add' u v := by
    funext i
    change (Pᵀ * (Matrix.of u + Matrix.of v) * Q) i.1 i.2 = _
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c v := by
    funext i
    change (Pᵀ * (c • Matrix.of v) * Q) i.1 i.2 = _
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]
private noncomputable def splitRates {I : Type*} (a : I → ℝ) :
    (I → ℝ) ≃ₗ[ℝ] (({i // a i ≤ 0} → ℝ) × ({i // ¬ a i ≤ 0} → ℝ)) :=
  { Equiv.piEquivPiSubtypeProd (fun i => a i ≤ 0) (fun _ => ℝ) with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
abbrev BoundaryParameters (k : ℕ) := (UpperTriangular k → ℝ) × ℝ
private noncomputable def regroup (k n : ℕ) : ExtendedCoordinates k n ≃ₗ[ℝ]
    (BoundaryParameters k × (Fin k → Fin n → ℝ)) where
  toFun x := ((x.1.2,x.2),x.1.1)
  invFun y := ((y.2,y.1.1),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private noncomputable def boundaryChart (P : Weight k k) (Q : Weight n n)
    (hP : Pᵀ * P = 1) (hPt : P * Pᵀ = 1) (hQ : Qᵀ * Q = 1) (hQt : Q * Qᵀ = 1)
    (a : Fin k × Fin n → ℝ) :
    ExtendedCoordinates k n ≃L[ℝ]
      ((BoundaryParameters k × ({i // a i ≤ 0} → ℝ)) × ({i // ¬ a i ≤ 0} → ℝ)) :=
  ((regroup k n).trans (((LinearEquiv.refl ℝ (BoundaryParameters k)).prodCongr
    ((frameEquiv P Q hP hPt hQ hQt).trans (splitRates a))).trans
      (LinearEquiv.prodAssoc ℝ _ _ _).symm)).toContinuousLinearEquiv
theorem exp_conjugate_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (e : E ≃L[ℝ] F) (D : E →L[ℝ] E) (v : F) (t : ℝ) :
    NormedSpace.exp ℝ (t • (e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap))) v =
      e (NormedSpace.exp ℝ (t • D) (e.symm v)) := by
  let L := e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)
  have hpow (n : ℕ) : ((t • L)^n) v = e (((t • D)^n) (e.symm v)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ih,pow_succ',ContinuousLinearMap.mul_apply]
      simp [L]
  have h₁ := (ContinuousLinearMap.apply ℝ F v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L))
  have h₂ := e.toContinuousLinearMap.hasSum ((ContinuousLinearMap.apply ℝ E (e.symm v)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • D)))
  apply HasSum.unique h₁
  simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,hpow,
    map_smul,ContinuousLinearEquiv.coe_coe] using h₂
theorem boundary_linear_cone {q t : ℝ} (hkn : k < n) (hq : 0 < q) (ht : 0 < t)
    {A : Weight n n} (hA : A.PosDef) (p : ExtendedCoordinates k n) (hμ : p.2 = 0)
    (hK : (symOf p.1.2).PosSemidef) (hne : symOf p.1.2 ≠ 0)
    (hKG : symOf p.1.2 * Matrix.of p.1.1 = 0) :
    let D := fderiv ℝ (extendedField q A) p
    ∃ a : Fin k × Fin n → ℝ, Nonempty {i // ¬ a i ≤ 0} ∧
      ∃ e : ExtendedCoordinates k n ≃L[ℝ]
        ((BoundaryParameters k × ({i // a i ≤ 0} → ℝ)) × ({i // ¬ a i ≤ 0} → ℝ)),
      ∃ d h : ℝ, d < h ∧ 1 < h ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
        ‖(e (NormedSpace.exp ℝ (t • D) (e.symm v))).1‖ ≤ d * ‖v.2‖ ∧
        h * ‖v.2‖ ≤ ‖(e (NormedSpace.exp ℝ (t • D) (e.symm v))).2‖ := by
  classical
  let G := Matrix.of p.1.1
  let K := symOf p.1.2
  let H := q • A - Gᵀ * G
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA.isHermitian.eq,
      Matrix.conjTranspose_eq_transpose_of_trivial,show Aᵀ = A by simpa using hA.isHermitian.eq]
  obtain ⟨P,Q,hP,hPt,hQ,hQt,hdiag⟩ := boundary_block_diagonal_coordinates hK.isHermitian hH
  let a (i : Fin k × Fin n) := hK.isHermitian.eigenvalues i.1 * hH.eigenvalues i.2
  obtain ⟨Δ,c,hc,hΔ,heig⟩ := exists_positive_eigenmatrix_of_boundary_block hkn hA hq G hK hne
  let fr := frameEquiv P Q hP hPt hQ hQt
  have hfr : fr Δ ≠ 0 := fun hz => hΔ (fr.injective (hz.trans fr.map_zero.symm))
  obtain ⟨ij,hij⟩ := Function.ne_iff.mp hfr
  have hi := hdiag Δ ij.1 ij.2
  change (Pᵀ * (K * Δ * H) * Q) ij.1 ij.2 = a ij * fr Δ ij at hi
  change K * Δ * H = c • Δ at heig
  rw [heig,Matrix.mul_smul,Matrix.smul_mul] at hi
  change c * fr Δ ij = a ij * fr Δ ij at hi
  have heqa := mul_right_cancel₀ hij hi
  haveI : Nonempty {i // ¬ a i ≤ 0} := ⟨ij,not_le.mpr (heqa ▸ hc)⟩
  let e := boundaryChart P Q hP hPt hQ hQt a
  let D := fderiv ℝ (extendedField q A) p
  let L := e.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)
  have hpar (w) : (L w).1.1 = 0 := by
    change (((D (e.symm w)).1.2,(D (e.symm w)).2) : BoundaryParameters k) = 0
    rw [show D (e.symm w) = _ from boundaryField_fderiv_apply q A p (e.symm w) hμ hKG]
    rfl
  have hcoord (w) (hw : w.1.1 = 0) (i : Fin k × Fin n) :
      fr (D (e.symm w)).1.1 i = a i * fr (e.symm w).1.1 i := by
    have hp : ((e.symm w).1.2,(e.symm w).2) = (0 : BoundaryParameters k) := by
      change (e (e.symm w)).1.1 = _
      rw [e.apply_symm_apply,hw]
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    change (e.symm w).1.2 = 0 at h₁
    change (e.symm w).2 = 0 at h₂
    have hz : symOf (0 : UpperTriangular k → ℝ) = 0 := by ext i j; simp [symOf]
    rw [show D (e.symm w) = _ from boundaryField_fderiv_apply q A p (e.symm w) hμ hKG]
    simp only [h₁,h₂,hz,Matrix.zero_mul,zero_add,mul_zero,zero_smul,add_zero]
    exact hdiag (Matrix.of (e.symm w).1.1) i.1 i.2
  have hleft (w) (hw : w.1.1 = 0) (i : {i // a i ≤ 0}) :
      (L w).1.2 i = a i * w.1.2 i := by
    have h := hcoord w hw i
    change (L w).1.2 i = a i * (e (e.symm w)).1.2 i at h
    simpa using h
  have hright (w) (hw : w.1.1 = 0) (i : {i // ¬ a i ≤ 0}) :
      (L w).2 i = a i * w.2 i := by
    have h := hcoord w hw i
    change (L w).2 i = a i * (e (e.symm w)).2 i at h
    simpa using h
  obtain ⟨g,d,h,hd,hh,hcone⟩ := cone_of_diagonal_generator L _ _ (fun i => i.2)
    (fun i => lt_of_not_ge i.2) hpar hleft hright ht
  refine ⟨a,inferInstance,e.trans g,d,h,hd,hh,fun w hw => ?_⟩
  have hh' := hcone w hw
  rwa [show NormedSpace.exp ℝ (t • L) (g.symm w) = _ from exp_conjugate_apply e D (g.symm w) t] at hh'
end HebbianPCA
end
section
open Set MeasureTheory Module
open scoped MeasureTheory
namespace HebbianPCA
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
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
end
section
open Filter Function Metric Set
open scoped NNReal Topology
namespace HebbianPCA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure LocalFlowSegment (f : E → E) (p : E) where
  duration : ℝ
  duration_pos : 0 < duration
  radius : ℝ
  radius_pos : 0 < radius
  region : Set E
  fieldConstant : ℝ≥0
  field_lipschitz : LipschitzOnWith fieldConstant f region
  seed_subset : ball p radius ⊆ region
  curve : E → ℝ → E
  initial : ∀ x, curve x 0 = x
  derivative : ∀ x ∈ ball p radius, ∀ t ∈ Icc 0 duration,
    HasDerivWithinAt (curve x) (f (curve x t)) (Icc 0 duration) t
  stays_in : ∀ x ∈ ball p radius, ∀ t, curve x t ∈ region
  extend_time : ∀ x ∈ ball p radius, ∀ t,
    curve x (projIcc 0 duration duration_pos.le t) = curve x t
private theorem exists_bounded_picard_solution [CompleteSpace E] {f : E → E} {x : E}
    {T R C : ℝ} {K : ℝ≥0}
    (h : IsPicardLindelof (fun _ => f) 0 0 T x K R C) :
    ∃ y : ℝ → E, y 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) ∧
      (∀ t, y t ∈ closedBall x R) ∧ ∀ t, y (projIcc 0 T h.ht₀.2 t) = y t := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h.norm_le₀
  let v : PicardLindelof E :=
    { toFun := fun _ => f
      tMin := 0
      tMax := T
      t₀ := ⟨0, h.ht₀⟩
      x₀ := x
      C := ⟨C, hC⟩
      R := ⟨R, h.hR⟩
      L := K
      isPicardLindelof := h }
  obtain ⟨g, hg⟩ := v.exists_fixed
  refine ⟨fun t => g (v.proj t), ?_, ?_, ?_, ?_⟩
  · have h0 : v.proj 0 = v.t₀ := v.proj_coe v.t₀
    change g (v.proj 0) = x
    rw [h0]
    exact g.map_t₀
  · intro t ht
    let u : Icc v.tMin v.tMax := ⟨t, ht⟩
    change HasDerivWithinAt (g ∘ v.proj) (v u (g (v.proj u))) (Icc v.tMin v.tMax) u
    simpa only [hg, v.proj_coe] using g.hasDerivWithinAt_next u
  · exact fun t => g.mem_closedBall (v.proj t)
  · intro t
    change g (v.proj (v.proj t)) = g (v.proj t)
    rw [v.proj_coe]
theorem exists_localFlowSegment [CompleteSpace E] {f : E → E} {p : E}
    (hf : ContDiffAt ℝ 1 f p) : Nonempty (LocalFlowSegment f p) := by
  classical
  obtain ⟨K, U, hU, hKLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let R := δ / 4
  have hR : 0 < R := by positivity
  let B := closedBall p (2 * R)
  have hBU : B ⊆ U := (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hδU
  have hBLip : LipschitzOnWith K f B := hKLip.mono hBU
  have hp : p ∈ B := mem_closedBall_self (by positivity)
  let C := 1 + ‖f p‖ + (K : ℝ) * (2 * R)
  have hC : 0 < C := by dsimp only [C]; positivity
  let T := R / C
  have hT : 0 < T := div_pos hR hC
  have hNorm (x : E) (hx : x ∈ B) : ‖f x‖ ≤ C := by
    have hD := (hBLip.dist_le_mul x hx p hp).trans
      (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    rw [dist_eq_norm] at hD
    have hTriangle := norm_sub_norm_le (f x) (f p)
    dsimp only [C]
    linarith only [hD, hTriangle]
  have hBall (x : E) (hx : x ∈ ball p R) : closedBall x R ⊆ B := by
    intro z hz
    change dist z p ≤ 2 * R
    exact (dist_triangle z x p).trans (by simpa only [two_mul] using add_le_add hz hx.le)
  have hPic (x : E) (hx : x ∈ ball p R) : IsPicardLindelof (fun _ => f) 0 0 T x K R C :=
    { ht₀ := ⟨le_rfl, hT.le⟩
      hR := hR.le
      lipschitz := fun _ _ => hBLip.mono (hBall x hx)
      cont := fun _ _ => continuousOn_const
      norm_le := fun _ _ z hz => hNorm z (hBall x hx hz)
      C_mul_le_R := by
        rw [sub_zero, sub_self, max_eq_left hT.le]
        dsimp only [T]
        have hEq : C * (R / C) = R := by field_simp
        rw [hEq] }
  choose Y hInit hDeriv hIn hExt using
    fun x : ball p R => exists_bounded_picard_solution (hPic x x.2)
  let X (x : E) (t : ℝ) := if hx : x ∈ ball p R then Y ⟨x, hx⟩ t else x
  refine ⟨{ duration := T
            duration_pos := hT
            radius := R
            radius_pos := hR
            region := B
            fieldConstant := K
            field_lipschitz := hBLip
            seed_subset := fun x hx => by
              change dist x p ≤ 2 * R
              exact hx.le.trans (by linarith only [hR])
            curve := X
            initial := ?_
            derivative := ?_
            stays_in := ?_
            extend_time := ?_ }⟩
  · intro x
    by_cases hx : x ∈ ball p R
    · simpa only [X, dif_pos hx] using hInit ⟨x, hx⟩
    · simp only [X, dif_neg hx]
  · intro x hx t ht
    simpa only [X, dif_pos hx] using hDeriv ⟨x, hx⟩ t ht
  · intro x hx t
    exact hBall x hx (by simpa only [X, dif_pos hx] using hIn ⟨x, hx⟩ t)
  · intro x hx t
    simpa only [X, dif_pos hx] using hExt ⟨x, hx⟩ t
namespace LocalFlowSegment
variable {f : E → E} {p : E} (S : LocalFlowSegment f p)
private theorem right_derivative_of_closed_interval {g : ℝ → E} {g' : E} {a b t : ℝ}
    (ht : t ∈ Ico a b) (h : HasDerivWithinAt g g' (Icc a b) t) :
    HasDerivWithinAt g g' (Ici t) t :=
  h.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Iio b, isOpen_Iio, ht.2, fun _ hu => ⟨ht.1.trans hu.2, hu.1.le⟩⟩
theorem right_derivative {x : E} (hx : x ∈ ball p S.radius) {t : ℝ}
    (ht : t ∈ Ico 0 S.duration) :
    HasDerivWithinAt (S.curve x) (f (S.curve x t)) (Ici t) t :=
  right_derivative_of_closed_interval ht (S.derivative x hx t ⟨ht.1, ht.2.le⟩)
theorem continuous_curve {x : E} (hx : x ∈ ball p S.radius) : Continuous (S.curve x) := by
  have hc : ContinuousOn (S.curve x) (Icc 0 S.duration) :=
    fun t ht => (S.derivative x hx t ht).continuousWithinAt
  have hProjected := (continuousOn_iff_continuous_restrict.mp hc).comp
    (continuous_projIcc (h := S.duration_pos.le) : Continuous (projIcc 0 S.duration S.duration_pos.le))
  convert hProjected using 1
  funext t
  exact (S.extend_time x hx t).symm
theorem agrees_on {x : E} (hx : x ∈ ball p S.radius) {y : ℝ → E} {T : ℝ}
    (hT : T ≤ S.duration) (hInit : y 0 = x)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hRegion : MapsTo y (Icc 0 T) S.region) : EqOn (S.curve x) y (Icc 0 T) := by
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S.region)
    (fun _ _ => S.field_lipschitz) (S.continuous_curve hx).continuousOn
    (fun _ ht => S.right_derivative hx ⟨ht.1, ht.2.trans_le hT⟩)
    (fun t _ => S.stays_in x hx t) (fun t ht => (hY t ht).continuousWithinAt)
    (fun t ht => right_derivative_of_closed_interval ht (hY t ⟨ht.1, ht.2.le⟩))
    (fun _ ht => hRegion ⟨ht.1, ht.2.le⟩) ((S.initial x).trans hInit.symm)
noncomputable def timeMapConstant : ℝ≥0 :=
  ⟨Real.exp ((S.fieldConstant : ℝ) * S.duration), (Real.exp_pos _).le⟩
theorem dist_curve_le {x y : E} (hx : x ∈ ball p S.radius) (hy : y ∈ ball p S.radius)
    (t : ℝ) : dist (S.curve x t) (S.curve y t) ≤ (S.timeMapConstant : ℝ) * dist x y := by
  let u := projIcc 0 S.duration S.duration_pos.le t
  rw [← S.extend_time x hx t, ← S.extend_time y hy t]
  have h0 : dist (S.curve x 0) (S.curve y 0) ≤ dist x y := by simp only [S.initial, le_refl]
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => S.region)
    (fun _ _ => S.field_lipschitz) (S.continuous_curve hx).continuousOn
    (fun _ ht => S.right_derivative hx ht) (fun t _ => S.stays_in x hx t)
    (S.continuous_curve hy).continuousOn (fun _ ht => S.right_derivative hy ht)
    (fun t _ => S.stays_in y hy t) h0 u u.2
  rw [sub_zero] at h
  change dist (S.curve x u) (S.curve y u) ≤ Real.exp ((S.fieldConstant : ℝ) * S.duration) * dist x y
  rw [mul_comm (Real.exp _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left u.2.2 S.fieldConstant.coe_nonneg)) dist_nonneg)
theorem lipschitz_timeMap (t : ℝ) :
    LipschitzOnWith S.timeMapConstant (fun x => S.curve x t) (ball p S.radius) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => S.dist_curve_le hx hy t
open MeasureTheory in
theorem continuousAt_uncurry {x : E} (hx : x ∈ ball p S.radius) (t : ℝ) :
    ContinuousAt (fun w : E × ℝ => S.curve w.1 w.2) (x, t) := by
  change Tendsto (fun w : E × ℝ => S.curve w.1 w.2) (𝓝 (x, t)) (𝓝 (S.curve x t))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L : ℝ := S.timeMapConstant
  have hL : 0 < L := Real.exp_pos _
  have hs : ∀ᶠ w : E × ℝ in 𝓝 (x, t), w.1 ∈ ball p S.radius :=
    continuous_fst.continuousAt (isOpen_ball.mem_nhds hx)
  have hdx : ∀ᶠ w : E × ℝ in 𝓝 (x, t), dist w.1 x < ε / (2 * L) :=
    Metric.tendsto_nhds.mp continuous_fst.continuousAt _ (by positivity)
  have hdt : ∀ᶠ w : E × ℝ in 𝓝 (x, t), dist (S.curve x w.2) (S.curve x t) < ε / 2 :=
    Metric.tendsto_nhds.mp ((S.continuous_curve hx).comp continuous_snd).continuousAt _ (by positivity)
  filter_upwards [hs, hdx, hdt] with w hw hwd hwt
  have hside : dist (S.curve w.1 w.2) (S.curve x w.2) < ε / 2 := by
    apply (S.dist_curve_le hw hx w.2).trans_lt
    calc
      L * dist w.1 x < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hwd hL
      _ = ε / 2 := by field_simp; ring
  exact (dist_triangle _ (S.curve x w.2) _).trans_lt (by linarith only [hside, hwt])
theorem stationary (h : f p = 0) : ∀ t ∈ Icc 0 S.duration, S.curve p t = p := by
  have hp : p ∈ ball p S.radius := mem_ball_self S.radius_pos
  exact S.agrees_on hp le_rfl rfl
    (fun t _ => by simpa only [h] using (hasDerivWithinAt_const t (Icc 0 S.duration) p))
    (fun _ _ => S.seed_subset hp)
theorem timeMap_hasStrictFDerivAt [CompleteSpace E] (h : f p = 0) {D : E →L[ℝ] E}
    (hf : HasStrictFDerivAt f D p) {T : ℝ} (hT : T ∈ Icc 0 S.duration) :
    HasStrictFDerivAt (fun x => S.curve x T) (NormedSpace.exp ℝ (T • D)) p := by
  apply timeMap_derivative_eq_exp hT.1 hf S.curve S.initial
  · exact fun t ht => S.stationary h t ⟨ht.1, ht.2.trans hT.2⟩
  · exact fun t _ => S.continuousAt_uncurry (mem_ball_self S.radius_pos) t
  · filter_upwards [ball_mem_nhds p S.radius_pos] with x hx
    exact ⟨(S.continuous_curve hx).continuousOn,
      fun _ ht => S.right_derivative hx ⟨ht.1, ht.2.trans_le hT.2⟩⟩
end LocalFlowSegment
end HebbianPCA
end
section
open Set MeasureTheory Metric Filter
open scoped Topology
namespace HebbianPCA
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
end
section
open Filter Set Metric
open scoped BigOperators Matrix NNReal Topology
namespace HebbianPCA
variable {k n : ℕ}
noncomputable def coordinateField (τ : ℝ) (A : Weight n n) (x : InitialCoordinates k n) :
    InitialCoordinates k n :=
  let W := Matrix.of x.1
  let M := symOf x.2
  (fun i j => rhsW A W M i j, fun ij => rhsM τ A W M ij.1.1 ij.1.2)
private theorem contDiffAt_matrix_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {X : E → Weight a b} {Y : E → Weight b c} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p)
    (hY : ∀ i j, ContDiffAt ℝ 1 (fun x => Y x i j) p) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ 1 (fun x => (X x * Y x) i j) p := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (hX i l).mul (hY l j)
private theorem contDiffAt_matrix_det_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p) :
    ContDiffAt ℝ 1 (fun x => (X x).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hX (σ i) i)
private theorem contDiffAt_matrix_inv_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {p : E}
    (hX : ∀ i j, ContDiffAt ℝ 1 (fun x => X x i j) p) (hdet : (X p).det ≠ 0)
    (i j : Fin k) : ContDiffAt ℝ 1 (fun x => (X x)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((contDiffAt_matrix_det_entries hX).inv hdet).mul
  apply contDiffAt_matrix_det_entries
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne h] using hX a b
private theorem contDiff_symOf_entries (i j : Fin k) :
    ContDiff ℝ 1 (fun u : UpperTriangular k → ℝ => symOf u i j) := by
  by_cases h : i ≤ j
  · simpa only [symOf, Matrix.of_apply, dif_pos h] using
      (contDiff_apply ℝ ℝ (n := 1) (⟨(i, j), h⟩ : UpperTriangular k))
  · simpa only [symOf, Matrix.of_apply, dif_neg h] using
      (contDiff_apply ℝ ℝ (n := 1) (⟨(j, i), le_of_not_ge h⟩ : UpperTriangular k))
theorem contDiffAt_coordinateField (τ : ℝ) (A : Weight n n) (x : InitialCoordinates k n)
    (hdet : (symOf x.2).det ≠ 0) : ContDiffAt ℝ 1 (coordinateField τ A) x := by
  let W : InitialCoordinates k n → Weight k n := fun y => Matrix.of y.1
  let M : InitialCoordinates k n → Weight k k := fun y => symOf y.2
  have hW (i : Fin k) (j : Fin n) : ContDiffAt ℝ 1 (fun y => W y i j) x :=
    ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).contDiffAt
  have hM (i j : Fin k) : ContDiffAt ℝ 1 (fun y => M y i j) x :=
    ((contDiff_symOf_entries i j).comp contDiff_snd).contDiffAt
  have hInv := contDiffAt_matrix_inv_entries hM hdet
  have hKWA : ∀ i j, ContDiffAt ℝ 1 (fun y => ((M y)⁻¹ * W y * A) i j) x :=
    contDiffAt_matrix_mul_entries (contDiffAt_matrix_mul_entries hInv hW)
      (fun _ _ => contDiffAt_const)
  have hCov : ∀ i j, ContDiffAt ℝ 1 (fun y => ((M y)⁻¹ * W y * A * (W y)ᵀ * (M y)⁻¹) i j) x :=
    contDiffAt_matrix_mul_entries (contDiffAt_matrix_mul_entries hKWA (fun i j => hW j i)) hInv
  have hFeed : ContDiffAt ℝ 1 (fun y i j => rhsW A (W y) (M y) i j) x := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    simp only [rhsW, filters, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact contDiffAt_const.mul ((hKWA i j).sub (hW i j))
  have hLateral : ContDiffAt ℝ 1
      (fun y (ij : UpperTriangular k) => rhsM τ A (W y) (M y) ij.1.1 ij.1.2) x := by
    refine contDiffAt_pi.mpr fun ij => ?_
    simp only [rhsM, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact contDiffAt_const.mul ((hCov ij.1.1 ij.1.2).sub (hM ij.1.1 ij.1.2))
  exact hFeed.prodMk hLateral
end HebbianPCA
end
section
open Filter Function Metric Set
open scoped Matrix NNReal Topology
namespace HebbianPCA
variable {k n : ℕ}
def admissibleCoordinates (k n : ℕ) : Set (InitialCoordinates k n) :=
  {x | (symOf x.2).PosDef}
def encodeWeights (W : Weight k n) (M : Weight k k) : InitialCoordinates k n :=
  (fun i j => W i j, fun ij => M ij.1.1 ij.1.2)
section FiniteTimeDependence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem reverse_distance_bound {f : E → E} {K : ℝ≥0} {B : ℝ → Set E}
    {x y : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzOnWith K f (B t))
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hXB : ∀ t ∈ Icc 0 T, x t ∈ B t) (hYB : ∀ t ∈ Icc 0 T, y t ∈ B t) :
    dist (x 0) (y 0) ≤ dist (x T) (y T) * Real.exp ((K : ℝ) * T) := by
  let reverseTime (u : ℝ) := T - u
  have hRev : MapsTo reverseTime (Icc 0 T) (Icc 0 T) := fun u hu =>
    ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  have hDeriv (z : ℝ → E) (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (f (z t)) (Icc 0 T) t)
      (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt (z ∘ reverseTime)
        (-f (z (reverseTime u))) (Ici u) u := by
    have hAffine : HasDerivWithinAt reverseTime (-1 : ℝ) (Icc 0 T) u :=
      ((hasDerivAt_id u).const_sub T).hasDerivWithinAt
    have hD := (hZ _ (hRev ⟨hu.1, hu.2.le⟩)).scomp u hAffine hRev
    have hOn : Icc (0 : ℝ) T ∈ 𝓝[Ici u] u :=
      mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hu.2, fun _ hw => ⟨hu.1.trans hw.2, hw.1.le⟩⟩
    simpa only [neg_one_smul] using hD.mono_of_mem_nhdsWithin hOn
  have hCont (z : ℝ → E) (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (f (z t)) (Icc 0 T) t) :
      ContinuousOn (z ∘ reverseTime) (Icc 0 T) :=
    (show ContinuousOn z (Icc 0 T) from fun u hu => (hZ u hu).continuousWithinAt).comp
      (continuous_const.sub continuous_id).continuousOn hRev
  have hNeg (u : ℝ) (hu : u ∈ Ico 0 T) :
      LipschitzOnWith K (fun z => -f z) (B (reverseTime u)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [dist_neg_neg] using (hLip _ (hRev ⟨hu.1, hu.2.le⟩)).dist_le_mul v hv w hw
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => -f z) (s := fun u => B (reverseTime u))
    hNeg (hCont x hX) (hDeriv x hX) (fun u hu => hXB _ (hRev ⟨hu.1, hu.2.le⟩))
    (hCont y hY) (hDeriv y hY) (fun u hu => hYB _ (hRev ⟨hu.1, hu.2.le⟩))
    (le_refl _) T ⟨hT, le_rfl⟩
  simpa only [comp_apply, reverseTime, sub_self, sub_zero] using h
theorem finite_time_flow_dist_bounds_near [ProperSpace E] {f : E → E} {s U : Set E}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {X : E → ℝ → E} {T : ℝ}
    (h0 : ∀ x ∈ s, X x 0 = x) (hX : ∀ x ∈ s, ∀ t ∈ Icc 0 T,
      X x t ∈ U ∧ HasDerivWithinAt (X x) (f (X x t)) (Icc 0 T) t)
    {p : E} (hp : p ∈ s) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0,
      ∀ t ∈ Icc 0 T, ∀ x ∈ ball p δ ∩ s, ∀ y ∈ ball p δ ∩ s,
        dist (X x t) (X y t) ≤ (C : ℝ) * dist x y ∧
        dist x y ≤ (C : ℝ) * dist (X x t) (X y t) := by
  have hCont (x : E) (hx : x ∈ s) : ContinuousOn (X x) (Icc 0 T) :=
    fun u hu => (hX x hx u hu).2.continuousWithinAt
  have hRight (x : E) (hx : x ∈ s) (u : ℝ) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt (X x) (f (X x u)) (Ici u) u := by
    apply (hX x hx u ⟨hu.1, hu.2.le⟩).2.mono_of_mem_nhdsWithin
    exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hu.2, fun _ hz => ⟨hu.1.trans hz.2, hz.1.le⟩⟩
  let K := X p '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hCont p hp)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hX p hp t ht).1
  obtain ⟨r, hr, hTh⟩ := hK.exists_cthickening_subset_open hU hKU
  have hSmooth : ContDiffOn ℝ 1 f U := fun z hz => (hf z hz).contDiffWithinAt
  obtain ⟨L, hL⟩ := hK.cthickening.bddAbove_image
    ((hSmooth.continuousOn_fderiv_of_isOpen hU le_rfl).mono hTh).nnnorm
  let B (t : ℝ) := closedBall (X p t) r
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzOnWith L f (B t) := by
    have hB : B t ⊆ cthickening r K :=
      closedBall_subset_cthickening (show X p t ∈ K from ⟨t, ht, rfl⟩) r
    exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hf z (hTh (hB hz))).differentiableAt le_rfl)
      (fun z hz => hL (mem_image_of_mem _ (hB hz))) (convex_closedBall _ _)
  let C := Real.exp ((L : ℝ) * T)
  have hC : 0 < C := Real.exp_pos _
  let δ := r / (2 * C)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hExp (t : ℝ) (ht : t ≤ T) : Real.exp ((L : ℝ) * t) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
  have hTrap (x : E) (hx : x ∈ ball p δ ∩ s) (t : ℝ) (ht : t ∈ Icc 0 T) : X x t ∈ B t := by
    let error (u : ℝ) := dist (X x u) (X p u)
    let exit := Icc 0 T ∩ error ⁻¹' Ici r
    have hError : ContinuousOn error (Icc 0 T) :=
      continuous_dist.comp_continuousOn ((hCont x hx.2).prodMk (hCont p hp))
    have hExit : IsCompact exit := isCompact_Icc.of_isClosed_subset
      (hError.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have hNoExit : ¬ exit.Nonempty := by
      intro hNonempty
      obtain ⟨b, hb⟩ := hExit.exists_isLeast hNonempty
      have hbT : b ∈ Icc 0 T := hb.1.1
      have hBefore (u : ℝ) (hu : u ∈ Ico 0 b) : X x u ∈ B u := by
        change error u ≤ r
        have hLt : error u < r := lt_of_not_ge fun hw => not_le_of_gt hu.2
          (hb.2 (show u ∈ exit from ⟨⟨hu.1, hu.2.le.trans hbT.2⟩, hw⟩))
        exact hLt.le
      have hInit : dist (X x 0) (X p 0) ≤ dist x p := by rw [h0 x hx.2, h0 p hp]
      have hSmall := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := B)
        (fun u hu => hLip u ⟨hu.1, hu.2.le.trans hbT.2⟩)
        ((hCont x hx.2).mono (Icc_subset_Icc_right hbT.2))
        (fun u hu => hRight x hx.2 u ⟨hu.1, hu.2.trans_le hbT.2⟩) hBefore
        ((hCont p hp).mono (Icc_subset_Icc_right hbT.2))
        (fun u hu => hRight p hp u ⟨hu.1, hu.2.trans_le hbT.2⟩)
        (fun _ _ => mem_closedBall_self hr.le) hInit b ⟨hbT.1, le_rfl⟩
      have hbsmall : error b < r := by
        calc
          error b ≤ dist x p * Real.exp ((L : ℝ) * (b - 0)) := hSmall
          _ ≤ dist x p * C := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left (hExp b hbT.2) dist_nonneg
          _ < δ * C := mul_lt_mul_of_pos_right hx.1 hC
          _ = r / 2 := by dsimp only [δ]; field_simp; ring
          _ < r := half_lt_self hr
      exact (not_le_of_gt hbsmall) hb.1.2
    have hErrorLt : error t < r :=
      lt_of_not_ge fun h => hNoExit ⟨t, ht, h⟩
    exact hErrorLt.le
  refine ⟨δ, hδ, ⟨C, hC.le⟩, fun t ht x hx y hy => ⟨?_, ?_⟩⟩
  · have hInit : dist (X x 0) (X y 0) ≤ dist x y := by rw [h0 x hx.2, h0 y hy.2]
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := B)
      (fun u hu => hLip u ⟨hu.1, hu.2.le.trans ht.2⟩)
      ((hCont x hx.2).mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hRight x hx.2 u ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu => hTrap x hx u ⟨hu.1, hu.2.le.trans ht.2⟩)
      ((hCont y hy.2).mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hRight y hy.2 u ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu => hTrap y hy u ⟨hu.1, hu.2.le.trans ht.2⟩) hInit t ⟨ht.1, le_rfl⟩
    change dist (X x t) (X y t) ≤ C * dist x y
    rw [sub_zero] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hExp t ht.2) dist_nonneg)
  · have h := reverse_distance_bound (B := B) ht.1
      (fun u hu => hLip u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu => (hX x hx.2 u ⟨hu.1, hu.2.trans ht.2⟩).2.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => (hX y hy.2 u ⟨hu.1, hu.2.trans ht.2⟩).2.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => hTrap x hx u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu => hTrap y hy u ⟨hu.1, hu.2.trans ht.2⟩)
    rw [h0 x hx.2, h0 y hy.2] at h
    change dist x y ≤ C * dist (X x t) (X y t)
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hExp t ht.2) dist_nonneg)
end FiniteTimeDependence
private theorem continuous_coordinate_lateral_matrix (k n : ℕ) :
    Continuous (fun x : InitialCoordinates k n => symOf x.2) := by
  apply continuous_matrix
  intro i j
  by_cases h : i ≤ j
  · simpa only [symOf, Matrix.of_apply, dif_pos h] using
      (continuous_apply (⟨(i, j), h⟩ : UpperTriangular k)).comp
        (continuous_snd : Continuous (Prod.snd : InitialCoordinates k n → UpperTriangular k → ℝ))
  · simpa only [symOf, Matrix.of_apply, dif_neg h] using
      (continuous_apply (⟨(j, i), le_of_not_ge h⟩ : UpperTriangular k)).comp
        (continuous_snd : Continuous (Prod.snd : InitialCoordinates k n → UpperTriangular k → ℝ))
theorem isOpen_admissibleCoordinates (k n : ℕ) : IsOpen (admissibleCoordinates k n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hPos : (symOf p.2).PosDef := hp
  let q (w : InitialCoordinates k n × (Fin k → ℝ)) :=
    dotProduct (star w.2) (symOf w.1.2 *ᵥ w.2)
  have hq : Continuous q := by
    dsimp only [q]
    simp only [star_trivial]
    exact continuous_snd.matrix_dotProduct
      (((continuous_coordinate_lateral_matrix k n).comp continuous_fst).matrix_mulVec continuous_snd)
  have hPositive : ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : Fin k → ℝ) 1, 0 < q (x, v) :=
    (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
      (P := fun x v => 0 < q (x, v)) fun v hv => by
        have hNe : v ≠ 0 := by
          intro he
          simp only [he, mem_sphere_zero_iff_norm, norm_zero, zero_ne_one] at hv
        exact hq.continuousAt (Ioi_mem_nhds (hPos.2 v hNe))
  filter_upwards [hPositive] with x hx
  change (symOf x.2).PosDef
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (symOf_isSymm x.2).eq
  · intro v hv
    let a := ‖v‖⁻¹
    let z := a • v
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hz : z ∈ sphere (0 : Fin k → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    have h := hx z hz
    simp only [q, z, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at h
    have hPositiveVec := (mul_pos_iff_of_pos_left ha).mp ((mul_pos_iff_of_pos_left ha).mp h)
    simpa only [star_trivial] using hPositiveVec
end HebbianPCA
end
section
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
end
section
open Set
open scoped BigOperators Matrix
namespace HebbianPCA
variable {k n : ℕ}
def defect (τ : ℝ) (W : Weight k n) (M : Weight k k) : Weight k k :=
  W * Wᵀ - (2 * τ) • (M * M)
theorem defect_leibniz {τ : ℝ} (hτ : τ ≠ 0) {A : Weight n n} (hA : A.IsSymm)
    (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • defect τ W M + (4 * (1 - 2 * τ)) • (M * M) := by
  let B := W * A * Wᵀ
  have hM_symm : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hInv_symm : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_symm]
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hWW : rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ =
      (2 : ℝ) • (M⁻¹ * B - W * Wᵀ) + (2 : ℝ) • (B * M⁻¹ - W * Wᵀ) := by
    simp only [rhsW, filters, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA.eq, hInv_symm,
      B, Matrix.mul_assoc]
  have hRhs : rhsM τ A W M = τ⁻¹ • (M⁻¹ * B * M⁻¹ - M) := by
    simp only [rhsM, B, Matrix.mul_assoc]
  have hLeft : (M⁻¹ * B * M⁻¹) * M = M⁻¹ * B :=
    Matrix.nonsing_inv_mul_cancel_right M _ hdet
  have hRight : M * (M⁻¹ * B * M⁻¹) = B * M⁻¹ := by
    rw [Matrix.mul_assoc M⁻¹ B M⁻¹, Matrix.mul_nonsing_inv_cancel_left M _ hdet]
  have hScalar : (2 * τ) * τ⁻¹ = 2 := by field_simp
  have hMM : (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (2 : ℝ) • (M⁻¹ * B - M * M + (B * M⁻¹ - M * M)) := by
    simp only [hRhs, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hLeft,
      hRight, ← smul_add, smul_smul, hScalar]
  rw [hWW, hMM, defect]
  module
theorem hasDerivWithinAt_matrix_mul_apply {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {X' : Weight a b} {Y' : Weight b c}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)
theorem IsSolution.hasDerivWithinAt_defect {τ : ℝ} (hτ : τ ≠ 0)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun s => defect τ (W s) (M s) i j)
      (((-4 : ℝ) • defect τ (W t) (M t) + (4 * (1 - 2 * τ)) • (M t * M t)) i j)
      (Ici 0) t := by
  obtain ⟨hM, hW', hM'⟩ := h t ht
  have hW'T : ∀ a b, HasDerivWithinAt (fun u => (W u)ᵀ a b)
      ((rhsW A (W t) (M t))ᵀ a b) (Ici 0) t := fun a b => hW' b a
  have hWW := hasDerivWithinAt_matrix_mul_apply hW' hW'T i j
  have hMM := hasDerivWithinAt_matrix_mul_apply hM' hM' i j
  rw [← defect_leibniz hτ hA (W t) hM]
  exact hWW.sub (hMM.const_smul (2 * τ))
noncomputable def normalizedDefect (τ : ℝ) (W : Weight k n) (M : Weight k k) : Weight k k :=
  (1 - 2 * τ)⁻¹ • defect τ W M
theorem smul_normalizedDefect {τ : ℝ} (hε : 1 - 2 * τ ≠ 0) (W : Weight k n) (M : Weight k k) :
    (1 - 2 * τ) • normalizedDefect τ W M = defect τ W M := by
  rw [normalizedDefect, smul_smul, mul_inv_cancel₀ hε, one_smul]
theorem IsSolution.hasDerivWithinAt_normalizedDefect {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun s => normalizedDefect τ (W s) (M s) i j)
      (((4 : ℝ) • (M t * M t - normalizedDefect τ (W t) (M t))) i j) (Ici 0) t := by
  let ε : ℝ := 1 - 2 * τ
  have hScalar : ε⁻¹ * (4 * ε) = 4 := by field_simp [show ε ≠ 0 from hε]
  have hRate : ε⁻¹ • ((-4 : ℝ) • defect τ (W t) (M t) + (4 * ε) • (M t * M t)) =
      (4 : ℝ) • (M t * M t - normalizedDefect τ (W t) (M t)) := by
    change _ = (4 : ℝ) • (M t * M t - ε⁻¹ • defect τ (W t) (M t))
    rw [smul_add, smul_smul, smul_smul, hScalar, smul_sub, smul_smul]
    module
  rw [← hRate]
  exact (h.hasDerivWithinAt_defect hτ hA ht i j).const_smul ε⁻¹
end HebbianPCA
end
section
open Set
open scoped Matrix BigOperators
namespace HebbianPCA
variable {k n : ℕ}
private theorem deriv_quadratic {D : ℝ → Weight k k} {L : Weight k k} {t : ℝ}
    (v : Fin k → ℝ)
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (L i j) (Ici 0) t) :
    HasDerivWithinAt (fun u => dotProduct (star v) (D u *ᵥ v))
      (dotProduct (star v) (L *ᵥ v)) (Ici 0) t := by
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (h i j).mul_const (v j)).const_mul (star v i)
private theorem weighted_comparison {D Q : ℝ → Weight k k} {rate coeff : ℝ}
    (hcoeff : 0 ≤ coeff) (hSym : ∀ t, 0 ≤ t → (D t).IsSymm)
    (hQ : ∀ t, 0 ≤ t → (Q t).PosSemidef)
    (hD : ∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun u => D u i j)
      (((-rate) • D t + coeff • Q t) i j) (Ici 0) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (rate * t) • D t - Real.exp (rate * s) • D s).PosSemidef := by
  constructor
  · change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, (hSym s hs).eq, (hSym t (hs.trans hst)).eq]
  · intro v
    let f := fun x : ℝ => Real.exp (rate * x) * dotProduct (star v) (D x *ᵥ v)
    let df := fun x : ℝ => (Real.exp (rate * x) * coeff) * dotProduct (star v) (Q x *ᵥ v)
    have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt f (df x) (Ici 0) x := by
      have he : HasDerivAt (fun u : ℝ => Real.exp (rate * u)) (Real.exp (rate * x) * rate) x := by
        simpa using ((hasDerivAt_id x).const_mul rate).exp
      have h := he.hasDerivWithinAt.mul (deriv_quadratic v (hD x hx))
      convert h using 1
      dsimp only [df]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      ring
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun x hx => (hd x hx).continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
        (fun x hx => mul_nonneg (mul_nonneg (Real.exp_pos _).le hcoeff)
          ((hQ x (interior_subset hx)).2 v))
    simpa only [f, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hmono hs (hs.trans hst) hst
private theorem defect_symm (τ : ℝ) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    (defect τ W M).IsSymm := by
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  simp only [Matrix.IsSymm, defect, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hMs]
theorem IsSolution.defect_exp_two_div_comparison {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (2 / τ * t) • defect τ (W t) (M t) -
      Real.exp (2 / τ * s) • defect τ (W s) (M s)).PosSemidef := by
  have hnonneg : 0 ≤ 2 / τ * (1 - 2 * τ) :=
    mul_nonneg (div_nonneg (by norm_num) hτ.le) (by linarith)
  apply weighted_comparison (D := fun x => defect τ (W x) (M x)) (Q := fun x => W x * (W x)ᵀ)
    hnonneg (fun x hx => defect_symm τ (W x) (h x hx).1) _ _ hs hst
  · intro x _
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (W x)
  · intro x hx i j
    have hrearrange :
        (-(2 / τ)) • defect τ (W x) (M x) + (2 / τ * (1 - 2 * τ)) • (W x * (W x)ᵀ) =
        (-4 : ℝ) • defect τ (W x) (M x) + (4 * (1 - 2 * τ)) • (M x * M x) := by
      ext i j
      simp only [defect, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      field_simp [hτ.ne']
      ring
    rw [hrearrange]
    exact h.hasDerivWithinAt_defect hτ.ne' hA hx i j
theorem psd_scale {r : ℕ} {P : Weight r r} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef := by
  constructor
  · have hs : Pᵀ = P := by simpa using hP.isHermitian.eq
    change _ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hs]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hP.2 v)
theorem IsSolution.defect_lower_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    (defect τ (W t) (M t) - Real.exp (-(2 / τ * t)) • defect τ (W 0) (M 0)).PosSemidef := by
  have he := h.defect_exp_two_div_comparison hτ hhalf hA (s := 0) (le_refl _) ht
  rw [mul_zero, Real.exp_zero, one_smul] at he
  have hd := psd_scale he (Real.exp_pos (-(2 / τ * t))).le
  rwa [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hd
private theorem covariance_lower_of_defect_comparison {τ a : ℝ} (ha : 0 ≤ a)
    {A : Weight n n} (haA : (A - a • 1).PosSemidef) (W : Weight k n)
    {M E : Weight k k} (hM : M.PosDef) (hD : (defect τ W M - E).PosSemidef) :
    (M⁻¹ * W * A * Wᵀ * M⁻¹ - (2 * τ * a) • (1 : Weight k k) -
      a • (M⁻¹ * E * M⁻¹)).PosSemidef := by
  let F := M⁻¹ * W
  have hMinv : M⁻¹ᴴ = M⁻¹ := hM.inv.isHermitian.eq
  have hWt : Wᴴ = Wᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
  have hFt : Fᴴ = Wᵀ * M⁻¹ := by
    change (M⁻¹ * W)ᴴ = _
    rw [Matrix.conjTranspose_mul, hWt, hMinv]
  have hCov := haA.mul_mul_conjTranspose_same F
  rw [hFt] at hCov
  have hGram := hD.mul_mul_conjTranspose_same M⁻¹
  rw [hMinv] at hGram
  have hdet := hM.det_pos.ne'.isUnit
  have hId : M⁻¹ * (M * M) * M⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_mul_cancel_left M M hdet, Matrix.mul_nonsing_inv M hdet]
  have hexpand : M⁻¹ * defect τ W M * M⁻¹ = F * (Wᵀ * M⁻¹) - (2 * τ) • 1 := by
    simp only [defect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hId]
    simp only [F, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hexpand] at hGram
  have hsum := hCov.add (psd_scale hGram ha)
  have heq : F * (A - a • 1) * (Wᵀ * M⁻¹) +
      a • (F * (Wᵀ * M⁻¹) - (2 * τ) • 1 - M⁻¹ * E * M⁻¹) =
      M⁻¹ * W * A * Wᵀ * M⁻¹ - (2 * τ * a) • 1 - a • (M⁻¹ * E * M⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub, smul_smul, F, Matrix.mul_assoc]
    module
  rwa [heq] at hsum
theorem IsSolution.lateral_rhs_lower_bound {τ a : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (ha : 0 ≤ a) {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    (τ • rhsM τ A (W t) (M t) + M t - (2 * τ * a) • 1 -
      a • ((M t)⁻¹ * (Real.exp (-(2 / τ * t)) • defect τ (W 0) (M 0)) * (M t)⁻¹)).PosSemidef := by
  simpa only [rhsM, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, sub_add_cancel] using
    covariance_lower_of_defect_comparison ha haA (W t) (h t ht).1
      (h.defect_lower_bound hτ hhalf hA ht)
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
def compress (E : Weight k r) (M : Weight k k) : Weight r r := Eᵀ * M * E
private theorem compress_symm {M : Weight k k} (hM : M.IsSymm) (E : Weight k r) :
    (compress E M).IsSymm := by
  simp only [Matrix.IsSymm, compress, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]
theorem compress_posSemidef {M : Weight k k} (hM : M.PosSemidef) (E : Weight k r) :
    (compress E M).PosSemidef := by
  simpa only [compress, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same E
private theorem exists_pos_lower_for_pos_entries (v : Fin k → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < v i → a ≤ v i := by
  classical
  let indices := Finset.univ.filter fun i => 0 < v i
  by_cases h : indices.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image indices v h
    exact ⟨v i, (Finset.mem_filter.mp hi).2,
      fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  · refine ⟨1, zero_lt_one, fun i hi => False.elim (h ?_)⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
private theorem real_spectral {M : Weight k k} (hM : M.IsHermitian) :
    let Q : Weight k k := hM.eigenvectorUnitary
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ M = Q * Matrix.diagonal hM.eigenvalues * Qᵀ := by
  simp only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact ⟨unitary.coe_star_mul_self hM.eigenvectorUnitary, unitary.coe_mul_star_self hM.eigenvectorUnitary,
    by simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.spectral_theorem⟩
theorem exists_posSemidef_sub_smul_one_of_posDef {A : Weight k k} (hA : A.PosDef) :
    ∃ a : ℝ, 0 < a ∧ (A - a • (1 : Weight k k)).PosSemidef := by
  let Q : Weight k k := hA.isHermitian.eigenvectorUnitary
  let v := hA.isHermitian.eigenvalues
  obtain ⟨_, hQQ, hSpectral⟩ := real_spectral hA.isHermitian
  obtain ⟨a, ha, hlower⟩ := exists_pos_lower_for_pos_entries v
  refine ⟨a, ha, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => v i - a)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hlower i (hA.eigenvalues_pos i))
  have hcap := hDiag.mul_mul_conjTranspose_same Q
  have hEq : Q * Matrix.diagonal (fun i => v i - a) * Qᴴ = A - a • (1 : Weight k k) := by
    change Q * Matrix.diagonal (fun i => v i - a) * Qᴴ = _
    rw [← Matrix.diagonal_sub v (fun _ => a), Matrix.conjTranspose_eq_transpose_of_trivial]
    have hDiag : Matrix.diagonal (fun _ : Fin k => a) = a • (1 : Weight k k) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hDiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hQQ, ← hSpectral]
  rwa [hEq] at hcap
theorem exists_posSemidef_add_smul_one_of_isSymm {M : Weight k k} (hM : M.IsSymm) :
    ∃ dneg : ℝ, 0 ≤ dneg ∧ (M + dneg • (1 : Weight k k)).PosSemidef := by
  have hH : M.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  let Q : Weight k k := hH.eigenvectorUnitary
  let v := hH.eigenvalues
  let dneg := ∑ i, |v i|
  obtain ⟨_, hQQ, hSpectral⟩ := real_spectral hH
  refine ⟨dneg, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => v i + dneg)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ v i + dneg
    have habs : |v i| ≤ dneg := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    linarith only [(neg_le_abs (v i)).trans habs]
  have hcap := hDiag.mul_mul_conjTranspose_same Q
  have hEq : Q * Matrix.diagonal (fun i => v i + dneg) * Qᴴ = M + dneg • (1 : Weight k k) := by
    have hDiag : Matrix.diagonal (fun _ : Fin k => dneg) = dneg • (1 : Weight k k) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [← Matrix.diagonal_add v (fun _ => dneg), Matrix.conjTranspose_eq_transpose_of_trivial,
      hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hQQ, ← hSpectral]
  rwa [hEq] at hcap
private theorem frame_projection_of_columns (Q : Weight k k) (P : Fin k → Prop)
    [DecidablePred P] (idx : Fin d ≃ {i // P i}) :
    let E : Weight k d := Matrix.of fun i j => Q i (idx j).1
    E * Eᵀ = Q * Matrix.diagonal (fun i => if P i then 1 else 0) * Qᵀ := by
  dsimp only
  ext i j
  have hsub : (∑ l : {l // P l}, Q i l.1 * Q j l.1) =
      ∑ l : Fin k, if P l then Q i l * Q j l else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin k))) (p := P)
        (fun l => Q i l * Q j l))
  calc
    _ = ∑ l : Fin d, Q i (idx l).1 * Q j (idx l).1 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    _ = ∑ l : {l // P l}, Q i l.1 * Q j l.1 :=
      idx.sum_comp (fun l : {l // P l} => Q i l.1 * Q j l.1)
    _ = ∑ l : Fin k, if P l then Q i l * Q j l else 0 := hsub
    _ = _ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : P l <;> simp [hl]
theorem exists_kernel_range_frames {K : Weight k k} (hK : K.PosSemidef) :
    ∃ (r d : ℕ) (U : Weight k d) (V : Weight k r) (κ : ℝ),
      0 < κ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧ U * Uᵀ + V * Vᵀ = 1 ∧
      K * V = 0 ∧ (K - κ • (U * Uᵀ)).PosSemidef := by
  classical
  let Q : Weight k k := hK.isHermitian.eigenvectorUnitary
  let e := hK.isHermitian.eigenvalues
  let P (i : Fin k) := 0 < e i
  let P₀ (i : Fin k) := ¬ P i
  let d := Fintype.card {i // P i}
  let r := Fintype.card {i // P₀ i}
  let u : Fin d ≃ {i // P i} := (Fintype.equivFin _).symm
  let v : Fin r ≃ {i // P₀ i} := (Fintype.equivFin _).symm
  let U : Weight k d := Matrix.of fun i j => Q i (u j).1
  let V : Weight k r := Matrix.of fun i j => Q i (v j).1
  let D : Weight k k := Matrix.diagonal fun i => if P i then 1 else 0
  let D₀ : Weight k k := Matrix.diagonal fun i => if P₀ i then 1 else 0
  obtain ⟨hQtQ, hQQt, hSpectral⟩ := real_spectral hK.isHermitian
  change K = Q * Matrix.diagonal e * Qᵀ at hSpectral
  obtain ⟨κ, hκ, hlower⟩ := exists_pos_lower_for_pos_entries e
  have hU : Uᵀ * U = 1 := by
    ext i j
    change (Qᵀ * Q) (u i).1 (u j).1 = (1 : Weight d d) i j
    rw [hQtQ, Matrix.one_apply, Matrix.one_apply]
    have heq : (u i).1 = (u j).1 ↔ i = j := ⟨fun h => u.injective (Subtype.ext h),
      fun h => congrArg (fun a => (u a).1) h⟩
    exact if_congr heq rfl rfl
  have hV : Vᵀ * V = 1 := by
    ext i j
    change (Qᵀ * Q) (v i).1 (v j).1 = (1 : Weight r r) i j
    rw [hQtQ, Matrix.one_apply, Matrix.one_apply]
    have heq : (v i).1 = (v j).1 ↔ i = j := ⟨fun h => v.injective (Subtype.ext h),
      fun h => congrArg (fun a => (v a).1) h⟩
    exact if_congr heq rfl rfl
  have hUV : Uᵀ * V = 0 := by
    ext i j
    change (Qᵀ * Q) (u i).1 (v j).1 = 0
    have hne : (u i).1 ≠ (v j).1 := fun h => (v j).2 (h ▸ (u i).2)
    rw [hQtQ, Matrix.one_apply, if_neg hne]
  have hUP : U * Uᵀ = Q * D * Qᵀ := frame_projection_of_columns Q P u
  have hVP : V * Vᵀ = Q * D₀ * Qᵀ := frame_projection_of_columns Q P₀ v
  have hProject : U * Uᵀ + V * Vᵀ = 1 := by
    have hSum : D + D₀ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hp : P i <;> simp [D, D₀, P₀, Matrix.diagonal_apply, Matrix.one_apply, hp]
      · simp [D, D₀, Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hUP, hVP, ← Matrix.add_mul, ← Matrix.mul_add, hSum, Matrix.mul_one, hQQt]
  have hKV : K * V = 0 := by
    ext i j
    have hEigen := congrFun (hK.isHermitian.mulVec_eigenvectorBasis (v j).1) i
    have hZero : e (v j).1 = 0 := le_antisymm (le_of_not_gt (v j).2) (hK.eigenvalues_nonneg _)
    change (K *ᵥ fun l => Q l (v j).1) i = 0
    simpa only [Q, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply, e, hZero, zero_smul]
      using hEigen
  refine ⟨r, d, U, V, κ, hκ, hU, hV, hUV, hProject, hKV, ?_⟩
  let diag := Matrix.diagonal fun i => e i - κ * (if P i then 1 else 0)
  have hDiag : diag.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ e i - κ * (if P i then 1 else 0)
    by_cases hp : P i
    · simpa only [if_pos hp, mul_one, sub_nonneg] using hlower i hp
    · simpa only [if_neg hp, mul_zero, sub_zero] using hK.eigenvalues_nonneg i
  have hLower := hDiag.mul_mul_conjTranspose_same Q
  have hDiagEq : diag = Matrix.diagonal e - κ • D := by
    dsimp only [diag, D]
    rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
    rfl
  simpa only [hDiagEq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← hUP, ← hSpectral] using hLower
private theorem dotProduct_self_nonneg (v : Fin r → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
private theorem dotProduct_cauchy_schwarz (v w : Fin r → ℝ) :
    dotProduct v w ^ 2 ≤ dotProduct v v * dotProduct w w := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
private theorem dotProduct_sq_mulVec {S : Weight r r} (hS : S.IsSymm) (v : Fin r → ℝ) :
    dotProduct v ((S * S) *ᵥ v) = dotProduct (S *ᵥ v) (S *ᵥ v) := by
  have hvec : v ᵥ* S = S *ᵥ v := by simpa only [hS.eq] using Matrix.vecMul_transpose S v
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
private theorem psd_cap_of_square_comparison {S : Weight r r} (hS : S.PosSemidef)
    {μ κ : ℝ} (hμ : 0 ≤ μ) (hκ : 0 < κ) (hcmp : (μ • S - κ • (S * S)).PosSemidef) :
    ((μ / κ) • (1 : Weight r r) - S).PosSemidef := by
  have hSymm : S.IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  constructor
  · change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hSymm.eq]
  · intro v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    let s := dotProduct v (S *ᵥ v)
    let p := dotProduct v v
    let z := dotProduct (S *ᵥ v) (S *ᵥ v)
    change s ≤ (μ / κ) * p
    have hsp : 0 ≤ s := by simpa only [s, star_trivial] using hS.2 v
    have hp : 0 ≤ p := dotProduct_self_nonneg v
    by_cases hzero : s = 0
    · rw [hzero]
      exact mul_nonneg (div_nonneg hμ hκ.le) hp
    have hspos : 0 < s := lt_of_le_of_ne hsp (Ne.symm hzero)
    have hz : κ * z ≤ μ * s := by
      simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_sq_mulVec hSymm, s, z] using hcmp.2 v
    have hprod : (κ * s) * s ≤ (μ * p) * s := by
      calc
        (κ * s) * s = κ * s ^ 2 := by ring
        _ ≤ κ * (p * z) := mul_le_mul_of_nonneg_left (dotProduct_cauchy_schwarz v (S *ᵥ v)) hκ.le
        _ = p * (κ * z) := by ring
        _ ≤ p * (μ * s) := mul_le_mul_of_nonneg_left hz hp
        _ = (μ * p) * s := by ring
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ).2
    exact mul_comm κ s ▸ (mul_le_mul_iff_of_pos_right hspos).1 hprod
theorem compress_le_of_scaledInverse_lower {M : Weight k k} (hM : M.PosDef)
    {μ κ : ℝ} (hμ : 0 ≤ μ) (hκ : 0 < κ) (E : Weight k r)
    (hK : (μ • M⁻¹ - κ • (E * Eᵀ)).PosSemidef) :
    ((μ / κ) • (1 : Weight r r) - compress E M).PosSemidef := by
  have hMs : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hd := hM.det_pos.ne'.isUnit
  have hLeft : (M * E)ᵀ * M⁻¹ * (M * E) = compress E M := by
    rw [Matrix.transpose_mul, hMs, Matrix.mul_assoc Eᵀ M M⁻¹,
      Matrix.mul_nonsing_inv M hd, Matrix.mul_one, compress, Matrix.mul_assoc]
  have hRight : (M * E)ᵀ * (E * Eᵀ) * (M * E) = compress E M * compress E M := by
    simp only [compress, Matrix.transpose_mul, hMs, Matrix.mul_assoc]
  have hcmp := hK.conjTranspose_mul_mul_same (M * E)
  apply psd_cap_of_square_comparison (compress_posSemidef hM.posSemidef E) hμ hκ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hLeft, hRight] using hcmp
private theorem scaledInverse_exp_eq {τ : ℝ} (hτ : τ ≠ 0) (M : ℝ → Weight k k) (t : ℝ) :
    scaledInverse τ M (Real.exp (t / τ)) = Real.exp (-(t / τ)) • (M t)⁻¹ := by
  rw [scaledInverse, originalTime_exp hτ, Real.exp_neg]
theorem IsSolution.compress_range_le {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (E : Weight k r) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (hframe : (Klimit - κ • (E * Eᵀ)).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((Real.exp (-(t / τ)) / κ) • (1 : Weight r r) - compress E (M t)).PosSemidef := by
  have hu : 1 ≤ Real.exp (t / τ) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have hc := (hdom _ hu).add hframe
  rw [sub_add_sub_cancel, scaledInverse_exp_eq hτ.ne'] at hc
  exact compress_le_of_scaledInverse_lower (h t ht).1 (Real.exp_pos _).le hκ E hc
private theorem psd_quadratic_cauchy_schwarz {M : Weight k k} (hM : M.PosSemidef)
    (x y : Fin k → ℝ) :
    dotProduct x (M *ᵥ y) ^ 2 ≤ dotProduct x (M *ᵥ x) * dotProduct y (M *ᵥ y) := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hM
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [Matrix.dotProduct_mulVec] using dotProduct_cauchy_schwarz (B *ᵥ x) (B *ᵥ y)
private theorem cross_block_quadratic (E : Weight k r) (V : Weight k d) (M : Weight k k)
    (x : Fin d → ℝ) (y : Fin r → ℝ) :
    dotProduct x ((Vᵀ * M * E) *ᵥ y) = dotProduct (V *ᵥ x) (M *ᵥ (E *ᵥ y)) := by
  rw [Matrix.mul_assoc Vᵀ M E, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
theorem cross_block_entry_sq_le {M : Weight k k} (hM : M.PosSemidef)
    (E : Weight k r) (V : Weight k d) {α b : ℝ} (hb : 0 ≤ b)
    (hE : (α • (1 : Weight r r) - compress E M).PosSemidef)
    (hV : (b • (1 : Weight d d) - compress V M).PosSemidef) (i : Fin d) (j : Fin r) :
    ((Vᵀ * M * E) i j) ^ 2 ≤ b * α := by
  let x : Fin d → ℝ := Pi.single i 1
  let y : Fin r → ℝ := Pi.single j 1
  have hEntry : (Vᵀ * M * E) i j = dotProduct x ((Vᵀ * M * E) *ᵥ y) := by
    simp only [x, y, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply]
  have hxCap : dotProduct (V *ᵥ x) (M *ᵥ (V *ᵥ x)) ≤ b := by
    rw [← cross_block_quadratic]
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul, compress, x,
      single_one_dotProduct, Pi.single_eq_same, mul_one] using hV.2 x
  have hyCap : dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) ≤ α := by
    rw [← cross_block_quadratic]
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul, compress, y,
      single_one_dotProduct, Pi.single_eq_same, mul_one] using hE.2 y
  have hy : 0 ≤ dotProduct (E *ᵥ y) (M *ᵥ (E *ᵥ y)) := by
    simpa only [star_trivial] using hM.2 (E *ᵥ y)
  rw [hEntry, cross_block_quadratic]
  exact (psd_quadratic_cauchy_schwarz hM (V *ᵥ x) (E *ᵥ y)).trans
    (mul_le_mul hxCap hyCap hy hb)
theorem IsSolution.cross_block_entry_sq_le {τ κ b : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hb : 0 ≤ b)
    {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (E : Weight k r) (V : Weight k d) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (hframe : (Klimit - κ • (E * Eᵀ)).PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hcap : (b • (1 : Weight d d) - compress V (M t)).PosSemidef) (i : Fin d) (j : Fin r) :
    ((Vᵀ * M t * E) i j) ^ 2 ≤ b * (Real.exp (-(t / τ)) / κ) :=
  HebbianPCA.cross_block_entry_sq_le (h t ht).1.posSemidef E V hb
    (h.compress_range_le hτ hκ E hdom hframe ht) hcap i j
theorem gram_le_frobenius_sq (X : Weight k r) :
    (((∑ i, ∑ j, (X i j) ^ 2) : ℝ) • (1 : Weight r r) - Xᵀ * X).PosSemidef := by
  have hGram : (Xᵀ * X).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self X
  constructor
  · have hS : (Xᵀ * X).IsSymm := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGram.eq
    change _ᴴ = _
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hS.eq]
  · intro v
    have hquad : dotProduct v ((Xᵀ * X) *ᵥ v) = dotProduct (X *ᵥ v) (X *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hquad]
    calc
      dotProduct (X *ᵥ v) (X *ᵥ v) = ∑ i, (dotProduct (X i) v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, pow_two]
      _ ≤ ∑ i, dotProduct (X i) (X i) * dotProduct v v :=
        Finset.sum_le_sum fun i _ => dotProduct_cauchy_schwarz (X i) v
      _ = (∑ i, ∑ j, X i j ^ 2) * dotProduct v v := by
        simp only [Finset.sum_mul, pow_two, dotProduct]
theorem IsSolution.compressed_lateral_rhs_lower {τ a dneg : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (ha : 0 ≤ a) {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (hD₀ : (defect τ (W 0) (M 0) + dneg • 1).PosSemidef)
    (V : Weight k r) (hV : Vᵀ * V = 1) {t : ℝ} (ht : 0 ≤ t) :
    let K := scaledInverse τ M (Real.exp (t / τ))
    (τ • compress V (rhsM τ A (W t) (M t)) + compress V (M t) -
      (2 * τ * a) • (1 : Weight r r) + (a * dneg) • ((K * V)ᵀ * (K * V))).PosSemidef := by
  let K := scaledInverse τ M (Real.exp (t / τ))
  let D₀ := defect τ (W 0) (M 0)
  let c := 2 * τ * a
  have hspan : 1 ≤ Real.exp (t / τ) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have hKsymm : K.IsSymm := h.scaledInverse_isSymm hτ.le hspan
  have hKherm : Kᴴ = K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hKsymm.eq
  have hscaled : (M t)⁻¹ * (Real.exp (-(2 / τ * t)) • D₀) * (M t)⁻¹ = K * D₀ * K := by
    have hexp : Real.exp (-(2 / τ * t)) = Real.exp (-(t / τ)) * Real.exp (-(t / τ)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hτ.ne']
      ring
    simp only [K, scaledInverse_exp_eq hτ.ne', Matrix.mul_smul, Matrix.smul_mul, smul_smul, hexp]
  have hL := h.lateral_rhs_lower_bound hτ hhalf ha hA haA ht
  change (_ - a • ((M t)⁻¹ * (Real.exp (-(2 / τ * t)) • D₀) * (M t)⁻¹)).PosSemidef at hL
  rw [hscaled] at hL
  have hPos := psd_scale (hD₀.conjTranspose_mul_mul_same K) ha
  change (a • (Kᴴ * (D₀ + dneg • 1) * K)).PosSemidef at hPos
  rw [hKherm] at hPos
  have hFull := hL.add hPos
  have hExpand : τ • rhsM τ A (W t) (M t) + M t - c • 1 - a • (K * D₀ * K) +
        a • (K * (D₀ + dneg • 1) * K) =
      τ • rhsM τ A (W t) (M t) + M t - c • 1 + (a * dneg) • (K * K) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_smul]
    module
  change (_ + a • (K * (D₀ + dneg • 1) * K)).PosSemidef at hFull
  rw [hExpand] at hFull
  have hCompressed := compress_posSemidef hFull V
  have hGram : Vᵀ * (K * K) * V = (K * V)ᵀ * (K * V) := by
    simp only [Matrix.transpose_mul, hKsymm.eq, Matrix.mul_assoc]
  simpa only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, hGram, c] using hCompressed
private theorem hasDerivWithinAt_compress {P : ℝ → Weight k k} {Z : Weight k k} (V : Weight k r)
    {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun x => P x i j) (Z i j) s t) (i j : Fin r) :
    HasDerivWithinAt (fun x => compress V (P x) i j) (compress V Z i j) s t := by
  have hVt (a : Fin r) (b : Fin k) :
      HasDerivWithinAt (fun _ : ℝ => Vᵀ a b) ((0 : Weight r k) a b) s t :=
    hasDerivWithinAt_const t s _
  have hV (a : Fin k) (b : Fin r) :
      HasDerivWithinAt (fun _ : ℝ => V a b) ((0 : Weight k r) a b) s t :=
    hasDerivWithinAt_const t s _
  have hd (a : Fin r) (b : Fin k) :
      HasDerivWithinAt (fun x => (Vᵀ * P x) a b) ((Vᵀ * Z) a b) s t := by
    simpa only [Matrix.zero_mul, zero_add] using hasDerivWithinAt_matrix_mul_apply hVt h a b
  simpa only [compress, Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply hd hV i j
private theorem hasDerivWithinAt_quadratic_compressed {P : ℝ → Weight r r} {Z : Weight r r}
    {s : Set ℝ} {t : ℝ} (v : Fin r → ℝ)
    (h : ∀ i j, HasDerivWithinAt (fun x => P x i j) (Z i j) s t) :
    HasDerivWithinAt (fun x => dotProduct v (P x *ᵥ v)) (dotProduct v (Z *ᵥ v)) s t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.sum (u := Finset.univ) fun j _ => (h i j).mul_const (v j)).const_mul (v i)
private theorem lateral_barrier {τ b s t : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (hst : s ≤ t)
    {P dP : ℝ → Weight r r} (hstart : (P s).PosSemidef) (hP : (P t).IsSymm)
    (hderiv : ∀ x, 0 ≤ x → ∀ i j, HasDerivWithinAt (fun y => P y i j) (dP x i j) (Ici 0) x)
    (hforce : ∀ x, s ≤ x → (τ • dP x + P x - b • (1 : Weight r r)).PosSemidef) :
    (P t - (b * (1 - Real.exp (-(τ⁻¹ * (t - s))))) • (1 : Weight r r)).PosSemidef := by
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP.sub (Matrix.isSymm_one.smul (b * (1 - Real.exp (-(τ⁻¹ * (t - s))))))).eq
  · intro v
    let Q (x : ℝ) := dotProduct v (P x *ᵥ v)
    let R (x : ℝ) := dotProduct v (dP x *ᵥ v)
    let p := dotProduct v v
    let f (x : ℝ) := Real.exp (τ⁻¹ * (x - s)) * (Q x - b * p)
    let df (x : ℝ) := Real.exp (τ⁻¹ * (x - s)) * τ⁻¹ * (τ * R x + Q x - b * p)
    have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt f (df x) (Ici 0) x := by
      have he : HasDerivAt (fun y : ℝ => Real.exp (τ⁻¹ * (y - s)))
          (Real.exp (τ⁻¹ * (x - s)) * τ⁻¹) x := by
        simpa only [mul_one] using (((hasDerivAt_id' x).sub_const s).const_mul τ⁻¹).exp
      have hq := (hasDerivWithinAt_quadratic_compressed v (hderiv x hx)).sub_const (b * p)
      convert he.hasDerivWithinAt.mul hq using 1
      change _ = _ + _ * R x
      dsimp only [df]
      field_simp [hτ.ne']
      ring
    have hpos (x : ℝ) (hx : s ≤ x) : 0 ≤ df x := by
      have hr : 0 ≤ τ * R x + Q x - b * p := by
        simpa only [Q, R, p, star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec_assoc, dotProduct_sub, dotProduct_add, dotProduct_smul,
          Matrix.one_mulVec, smul_eq_mul] using (hforce x hx).2 v
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hτ.le)) hr
    have hmono : MonotoneOn f (Ici s) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (fun x hx => (hd x (hs.trans hx)).continuousWithinAt.mono (Ici_subset_Ici.mpr hs))
        (fun x hx => (hd x (hs.trans (interior_subset hx))).mono
          (interior_subset.trans (Ici_subset_Ici.mpr hs)))
        (fun x hx => hpos x (interior_subset hx))
    have hq0 : 0 ≤ Q s := by simpa only [Q, star_trivial] using hstart.2 v
    have hbase : -(b * p) ≤ f s := by
      simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith only [hq0]
    have hl := hbase.trans (hmono (left_mem_Ici : s ∈ Ici s) (mem_Ici.mpr hst) hst)
    have hscaled := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-(τ⁻¹ * (t - s)))).le
    dsimp only [f] at hscaled
    rw [← mul_assoc (Real.exp _) (Real.exp _) _, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hscaled
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    change _ * p ≤ Q t
    nlinarith only [hscaled]
theorem IsSolution.eventually_compress_kernel_lower {τ a dneg c : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (ha : 0 ≤ a) (hdneg : 0 ≤ dneg) (hc : c < 2 * τ * a)
    {A : Weight n n} (hA : A.IsSymm) (haA : (A - a • 1).PosSemidef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (hD₀ : (defect τ (W 0) (M 0) + dneg • 1).PosSemidef)
    {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (V : Weight k r) (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) :
    ∀ᶠ t in atTop, (compress V (M t) - c • (1 : Weight r r)).PosSemidef := by
  let b := (c + 2 * τ * a) / 2
  let P := fun t => compress V (M t)
  let dP := fun t => compress V (rhsM τ A (W t) (M t))
  let X := fun t : ℝ => scaledInverse τ M (Real.exp (t / τ)) * V
  let m := fun t : ℝ => ∑ i, ∑ j, (X t i j) ^ 2
  have hcb : c < b := by dsimp [b]; linarith only [hc]
  have hb : b < 2 * τ * a := by dsimp [b]; linarith only [hc]
  have htime : Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)
  have hX : Tendsto X atTop (𝓝 (0 : Weight k r)) := by
    have hmul : Continuous (fun K : Weight k k => K * V) := continuous_id.matrix_mul continuous_const
    simpa only [X, Function.comp_def, hKV] using (hmul.tendsto Klimit).comp (hK.comp htime)
  have hm : Tendsto m atTop (𝓝 0) := by
    have hcont : Continuous (fun Z : Weight k r => ∑ i, ∑ j, (Z i j) ^ 2) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_apply_apply i j).pow 2
    simpa [m, Function.comp_def] using (hcont.tendsto (0 : Weight k r)).comp hX
  have heps : ∀ᶠ t in atTop, (a * dneg) * m t < 2 * τ * a - b := by
    have hz : Tendsto (fun t => (a * dneg) * m t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hm.const_mul (a * dneg)
    exact (tendsto_order.1 hz).2 _ (sub_pos.mpr hb)
  obtain ⟨s, hs, hsmall⟩ : ∃ s : ℝ, 0 ≤ s ∧ ∀ t, s ≤ t →
      (a * dneg) * m t < 2 * τ * a - b := by
    obtain ⟨s, hs⟩ := eventually_atTop.mp heps
    exact ⟨max s 0, le_max_right _ _, fun t ht => hs t ((le_max_left _ _).trans ht)⟩
  have hforce (t : ℝ) (ht : s ≤ t) :
      (τ • dP t + P t - b • (1 : Weight r r)).PosSemidef := by
    have hLower := h.compressed_lateral_rhs_lower hτ hhalf ha hA haA hD₀ V hV (hs.trans ht)
    change (τ • dP t + P t - (2 * τ * a) • (1 : Weight r r) +
      (a * dneg) • ((X t)ᵀ * X t)).PosSemidef at hLower
    have hmCap := psd_scale (gram_le_frobenius_sq (X t)) (mul_nonneg ha hdneg)
    change ((a * dneg) • (m t • (1 : Weight r r) - (X t)ᵀ * X t)).PosSemidef at hmCap
    have hcCap : 0 ≤ 2 * τ * a - b - (a * dneg) * m t :=
      sub_nonneg.mpr (hsmall t ht).le
    have hpsd := (hLower.add hmCap).add (psd_scale Matrix.PosSemidef.one hcCap)
    have heq :
        τ • dP t + P t - (2 * τ * a) • (1 : Weight r r) + (a * dneg) • ((X t)ᵀ * X t) +
          (a * dneg) • (m t • 1 - (X t)ᵀ * X t) +
          (2 * τ * a - b - (a * dneg) * m t) • 1 = τ • dP t + P t - b • 1 := by
      module
    rwa [heq] at hpsd
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(τ⁻¹ * (t - s)))) atTop (𝓝 0) := by
    have hsTime : Tendsto (fun t : ℝ => t - s) atTop atTop := by
      refine tendsto_atTop.2 (fun c' => ?_)
      filter_upwards [eventually_ge_atTop (c' + s)] with x hx
      linarith only [hx]
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp
      (hsTime.const_mul_atTop_of_neg (neg_neg_of_pos (inv_pos.mpr hτ)))
  have hApproach : Tendsto (fun t : ℝ => b * (1 - Real.exp (-(τ⁻¹ * (t - s))))) atTop (𝓝 b) := by
    simpa only [sub_zero, mul_one] using (hExp.const_sub (1 : ℝ)).const_mul b
  filter_upwards [eventually_ge_atTop s, (tendsto_order.1 hApproach).1 c hcb] with t ht hc'
  have hMpos (x : ℝ) (hx : 0 ≤ x) := (h x hx).1
  have hMsym : (M t).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hMpos t (hs.trans ht)).isHermitian.eq
  have hCompar := lateral_barrier (P := P) (dP := dP) hτ hs ht
    (compress_posSemidef (hMpos s hs).posSemidef V) (compress_symm hMsym V)
    (fun x hx => hasDerivWithinAt_compress V (h x hx).2.2) hforce
  let z := b * (1 - Real.exp (-(τ⁻¹ * (t - s))))
  have hRest : 0 ≤ z - c := by exact sub_nonneg.mpr hc'.le
  have hsummed := hCompar.add (psd_scale (r := r) Matrix.PosSemidef.one hRest)
  have heq : P t - z • (1 : Weight r r) + (z - c) • 1 = P t - c • 1 := by module
  rwa [heq] at hsummed
end HebbianPCA
end
section
open Set
open scoped BigOperators Matrix
namespace HebbianPCA
variable {k n : ℕ}
private theorem hasDerivWithinAt_trace {X : ℝ → Weight k k} {X' : Weight k k}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (X u)) (Matrix.trace X') s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hX i i
private theorem trace_cube_leibniz (τ : ℝ) (A : Weight n n) (W : Weight k n)
    {M : Weight k k} (hM : M.PosDef) :
    let R := rhsM τ A W M
    Matrix.trace ((R * M + M * R) * M + (M * M) * R) =
      (3 * τ⁻¹) * (Matrix.trace (W * A * Wᵀ) - Matrix.trace (M * M * M)) := by
  let Q := W * A * Wᵀ
  let R := rhsM τ A W M
  change Matrix.trace ((R * M + M * R) * M + (M * M) * R) =
    (3 * τ⁻¹) * (Matrix.trace Q - Matrix.trace (M * M * M))
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hCancel : M * (M⁻¹ * Q * M⁻¹) * M = Q := by
    rw [Matrix.mul_assoc M⁻¹ Q M⁻¹, Matrix.mul_nonsing_inv_cancel_left M _ hdet,
      Matrix.nonsing_inv_mul_cancel_right M Q hdet]
  have hSandwich : M * R * M = τ⁻¹ • (Q - M * M * M) := by
    change M * (τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)) * M = _
    rw [show M⁻¹ * W * A * Wᵀ * M⁻¹ = M⁻¹ * Q * M⁻¹ by simp only [Q, Matrix.mul_assoc]]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hCancel]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_cycle R M M,
    ← Matrix.trace_mul_cycle M R M, hSandwich, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  ring
theorem IsSolution.hasDerivWithinAt_trace_lateral_cube {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Matrix.trace (M s * M s * M s))
      ((3 * τ⁻¹) * (Matrix.trace (W t * A * (W t)ᵀ) - Matrix.trace (M t * M t * M t)))
      (Ici 0) t := by
  obtain ⟨hM, _, hd⟩ := h t ht
  rw [← trace_cube_leibniz τ A (W t) hM]
  exact hasDerivWithinAt_trace
    (hasDerivWithinAt_matrix_mul_apply (hasDerivWithinAt_matrix_mul_apply hd hd) hd)
private theorem trace_nonneg {P : Weight k k} (hP : P.PosSemidef) : 0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hP.2 (Pi.single i 1)
private theorem trace_pow_eigenvalues {M : Weight k k} (hM : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i, (hM.eigenvalues i) ^ p := by
  let U : Weight k k := hM.eigenvectorUnitary
  let E := Matrix.diagonal hM.eigenvalues
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * star U = 1 := unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hSpec : M = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E] using hM.spectral_theorem
  have hc : SemiconjBy U E M := by
    change U * E = M * U
    rw [hSpec, Matrix.mul_assoc (U * E) (star U) U, hU, Matrix.mul_one]
  have hp : M ^ p = U * E ^ p * star U := by
    have hp := congrArg (fun X : Weight k k => X * star U) (hc.pow_right p).eq
    change U * E ^ p * star U = M ^ p * U * star U at hp
    rw [Matrix.mul_assoc (M ^ p) U (star U), hU', Matrix.mul_one] at hp
    exact hp.symm
  rw [hp, Matrix.trace_mul_cycle U (E ^ p) (star U), hU, Matrix.one_mul]
  simp only [E, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]
private theorem quad_sub_cube_le_cube {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x ^ 2 - x ^ 3 ≤ a ^ 3 := by
  by_cases h : x ≤ a
  · have h₁ : a * x ^ 2 ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) ha
    nlinarith only [h₁, pow_nonneg hx 3]
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr (le_of_not_ge h))
    nlinarith only [h₁, pow_nonneg ha 3]
private theorem trace_quad_sub_cube_le {M : Weight k k} (hM : M.PosDef) {a : ℝ} (ha : 0 ≤ a) :
    a * Matrix.trace (M * M) - Matrix.trace (M * M * M) ≤ (k : ℝ) * a ^ 3 := by
  rw [← pow_two, ← show M ^ 3 = M ^ 2 * M from pow_succ M 2, trace_pow_eigenvalues hM.isHermitian,
    trace_pow_eigenvalues hM.isHermitian, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i _ => quad_sub_cube_le_cube ha (hM.eigenvalues_pos i).le :
      (∑ i : Fin k, (a * (hM.isHermitian.eigenvalues i) ^ 2 - (hM.isHermitian.eigenvalues i) ^ 3)) ≤
      ∑ _ : Fin k, a ^ 3)
private theorem trace_square_nonneg {M : Weight k k} (hM : M.PosDef) :
    0 ≤ Matrix.trace (M * M) := by
  rw [← pow_two, trace_pow_eigenvalues hM.isHermitian]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
private theorem trace_cube_nonneg {M : Weight k k} (hM : M.PosDef) :
    0 ≤ Matrix.trace (M * M * M) := by
  rw [← pow_two, ← show M ^ 3 = M ^ 2 * M from pow_succ M 2, trace_pow_eigenvalues hM.isHermitian]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_pos i).le 3
private theorem trace_covariance_le {b : ℝ} {A : Weight n n}
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) (W : Weight k n) :
    Matrix.trace (W * A * Wᵀ) ≤ b * Matrix.trace (W * Wᵀ) := by
  have hs := trace_nonneg (hcap.mul_mul_conjTranspose_same W)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg] using hs
private theorem trace_gram_eq_trace_defect (τ : ℝ) (W : Weight k n) (M : Weight k k) :
    Matrix.trace (W * Wᵀ) = Matrix.trace (defect τ W M) + (2 * τ) * Matrix.trace (M * M) := by
  simp only [defect, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]
def traceBoundEnergy (τ b : ℝ) (W : Weight k n) (M : Weight k k) : ℝ :=
  τ * Matrix.trace (M * M * M) + b * Matrix.trace (defect τ W M)
def traceBoundRate (τ b : ℝ) (A : Weight n n) (W : Weight k n) (M : Weight k k) : ℝ :=
  3 * (Matrix.trace (W * A * Wᵀ) - Matrix.trace (M * M * M)) +
  b * (-4 * Matrix.trace (defect τ W M) + (4 * (1 - 2 * τ)) * Matrix.trace (M * M))
theorem IsSolution.hasDerivWithinAt_trace_bound_energy {τ : ℝ} (hτ : τ ≠ 0) (b : ℝ)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => traceBoundEnergy τ b (W s) (M s))
      (traceBoundRate τ b A (W t) (M t)) (Ici 0) t := by
  have hd := hasDerivWithinAt_trace (h.hasDerivWithinAt_defect hτ hA ht)
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hd
  have hc : τ * (3 * τ⁻¹) = 3 := by field_simp
  convert ((h.hasDerivWithinAt_trace_lateral_cube ht).const_mul τ).add (hd.const_mul b) using 1
  rw [traceBoundRate, ← mul_assoc τ (3 * τ⁻¹), hc]
theorem trace_bound_rate_add_energy_le {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 ≤ b) {A : Weight n n} (hcap : (b • (1 : Weight n n) - A).PosSemidef)
    (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    traceBoundRate τ b A W M + traceBoundEnergy τ b W M ≤ (k : ℝ) * (4 * b) ^ 3 := by
  have htr := trace_covariance_le hcap W
  rw [trace_gram_eq_trace_defect τ W M] at htr
  have hPoly := trace_quad_sub_cube_le hM (show 0 ≤ 4 * b by positivity)
  have hy := mul_nonneg (mul_nonneg hb (show 0 ≤ 2 * τ by positivity)) (trace_square_nonneg hM)
  have hz := mul_nonneg (show 0 ≤ 2 - τ by linarith) (trace_cube_nonneg hM)
  unfold traceBoundRate traceBoundEnergy
  nlinarith only [htr, hPoly, hy, hz]
private theorem exp_comparison {E E' : ℝ → ℝ} {C : ℝ}
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t)
    (hRate : ∀ t, 0 ≤ t → E' t + E t ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ C + |E 0 - C| := by
  let H := fun s => Real.exp s * (E s - C)
  let H' := fun s => Real.exp s * (E' s + E s - C)
  have hH (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt H (H' s) (Ici 0) s := by
    convert (Real.hasDerivAt_exp s).hasDerivWithinAt.mul ((hE s hs).sub_const C) using 1
    dsimp only [H']
    ring
  have ha : AntitoneOn H (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hH s hs).continuousWithinAt)
    (fun s hs => (hH s (interior_subset hs)).mono interior_subset)
    (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
      (sub_nonpos.mpr (hRate s (interior_subset hs))))
  have hp := ha (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici) ht ht
  change Real.exp t * (E t - C) ≤ Real.exp 0 * (E 0 - C) at hp
  rw [Real.exp_zero, one_mul] at hp
  have hu := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-t)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hu
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have habs := (mul_le_mul_of_nonneg_left (le_abs_self (E 0 - C)) (Real.exp_pos (-t)).le).trans
    (mul_le_of_le_one_left (abs_nonneg (E 0 - C)) he)
  linarith only [hu, habs]
private theorem trace_bound_energy_upper {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 ≤ b) {A : Weight n n} (hA : A.IsSymm)
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let C := (k : ℝ) * (4 * b) ^ 3
    traceBoundEnergy τ b (W t) (M t) ≤ C + |traceBoundEnergy τ b (W 0) (M 0) - C| :=
  exp_comparison (fun _ hs => h.hasDerivWithinAt_trace_bound_energy hτ.ne' b hA hs)
    (fun s hs => trace_bound_rate_add_energy_le hτ hhalf hb hcap (W s) (h s hs).1) ht
private theorem trace_defect_lower {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    -|Matrix.trace (defect τ (W 0) (M 0))| ≤ Matrix.trace (defect τ (W t) (M t)) := by
  let d := Matrix.trace (defect τ (W 0) (M 0))
  let e := Real.exp (-(2 / τ * t))
  have hd := trace_nonneg (h.defect_lower_bound hτ hhalf hA ht)
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at hd
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (div_nonneg (by norm_num) hτ.le) ht))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have hl : -|d| ≤ e * (-|d|) := by
    have hu := mul_le_of_le_one_left (abs_nonneg d) he
    rw [mul_neg]
    exact neg_le_neg hu
  exact hl.trans ((mul_le_mul_of_nonneg_left (neg_abs_le d) he₀).trans hd)
theorem IsSolution.uniform_gram_trace_bound_of_cap {τ b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hb : 0 < b) {A : Weight n n} (hA : A.IsSymm)
    (hcap : (b • (1 : Weight n n) - A).PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      Matrix.trace (W t * (W t)ᵀ) + Matrix.trace (M t * M t) ≤ C := by
  let C₀ := (k : ℝ) * (4 * b) ^ 3
  let B := C₀ + |traceBoundEnergy τ b (W 0) (M 0) - C₀|
  let d₀ := Matrix.trace (defect τ (W 0) (M 0))
  let Y := (k : ℝ) + (B + b * |d₀|) / τ
  have hB : 0 ≤ B := by dsimp only [B, C₀]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  refine ⟨B / b + (1 + 2 * τ) * Y, by positivity, ?_⟩
  intro t ht
  let d := Matrix.trace (defect τ (W t) (M t))
  let y := Matrix.trace (M t * M t)
  let z := Matrix.trace (M t * M t * M t)
  have hE : τ * z + b * d ≤ B := trace_bound_energy_upper hτ hhalf hb.le hA hcap h ht
  have hfloor : -|d₀| ≤ d := trace_defect_lower hτ hhalf hA h ht
  have hz : 0 ≤ z := trace_cube_nonneg (h t ht).1
  have hz_upper : z ≤ (B + b * |d₀|) / τ := by
    apply (le_div_iff₀ hτ).2
    nlinarith only [hE, mul_le_mul_of_nonneg_left hfloor hb.le]
  have hy : y ≤ Y := by
    have hCube : y - z ≤ (k : ℝ) := by
      simpa only [one_mul, one_pow, mul_one] using
        trace_quad_sub_cube_le (h t ht).1 (show (0 : ℝ) ≤ 1 from zero_le_one)
    dsimp only [Y]
    linarith only [hCube, hz_upper]
  have hd : d ≤ B / b := by
    apply (le_div_iff₀ hb).2
    nlinarith only [hE, mul_nonneg hτ.le hz]
  rw [trace_gram_eq_trace_defect τ (W t) (M t)]
  change d + (2 * τ) * y + y ≤ B / b + (1 + 2 * τ) * Y
  calc
    _ ≤ B / b + (2 * τ) * Y + Y :=
      add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hy (by positivity))) hy
    _ = _ := by ring
private theorem exists_covariance_cap {A : Weight n n} (hA : A.PosSemidef) :
    ∃ b : ℝ, 0 < b ∧ (b • (1 : Weight n n) - A).PosSemidef := by
  let e := hA.isHermitian.eigenvalues
  let b := 1 + ∑ i, e i
  let U : Weight n n := hA.isHermitian.eigenvectorUnitary
  let E := Matrix.diagonal e
  have he (i : Fin n) : 0 ≤ e i := hA.eigenvalues_nonneg i
  have hSpec : A = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E, e] using hA.isHermitian.spectral_theorem
  have hU : U * star U = 1 := unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => he i)
  refine ⟨b, hb, ?_⟩
  have hDiag : (Matrix.diagonal (fun i => b - e i)).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ?_
    have hi : e i ≤ ∑ j, e j := Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)
    dsimp only [b]
    linarith only [hi]
  have hDiag_eq : Matrix.diagonal (fun i => b - e i) = b • (1 : Weight n n) - E := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hPos := hDiag.mul_mul_conjTranspose_same U
  rwa [hDiag_eq, ← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU, ← hSpec] at hPos
theorem IsSolution.uniform_frobenius_sq_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      (∑ i, ∑ j, W t i j ^ 2) + ∑ i, ∑ j, M t i j ^ 2 ≤ C := by
  obtain ⟨b, hb, hcap⟩ := exists_covariance_cap hA
  have hAs : A.IsSymm := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  obtain ⟨C, hC, hu⟩ := h.uniform_gram_trace_bound_of_cap hτ hhalf hb hAs hcap
  refine ⟨C, hC, fun t ht => ?_⟩
  have hM : (M t)ᵀ = M t := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (h t ht).1.isHermitian.eq
  have hGram : Matrix.trace (M t * M t) = Matrix.trace (M t * (M t)ᵀ) := by rw [hM]
  have ht' := hu t ht
  rw [hGram] at ht'
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using ht'
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
private def pairing {a b : ℕ} (X Y : Weight a b) : ℝ := Matrix.trace (Xᵀ * Y)
private theorem pairing_comm {a b : ℕ} (X Y : Weight a b) : pairing X Y = pairing Y X := by
  unfold pairing
  rw [← Matrix.trace_transpose (Xᵀ * Y), Matrix.transpose_mul, Matrix.transpose_transpose]
private theorem pairing_add {a b : ℕ} (X Y Z : Weight a b) :
    pairing X (Y + Z) = pairing X Y + pairing X Z := by
  simp only [pairing, Matrix.mul_add, Matrix.trace_add]
private theorem pairing_sub {a b : ℕ} (X Y Z : Weight a b) :
    pairing X (Y - Z) = pairing X Y - pairing X Z := by
  simp only [pairing, Matrix.mul_sub, Matrix.trace_sub]
private theorem pairing_smul {a b : ℕ} (c : ℝ) (X Y : Weight a b) :
    pairing X (c • Y) = c * pairing X Y := by
  simp only [pairing, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
private theorem pairing_neg {a b : ℕ} (X Y : Weight a b) : pairing X (-Y) = -pairing X Y := by
  simp only [pairing, Matrix.mul_neg, Matrix.trace_neg]
private theorem pairing_self {a b : ℕ} (X : Weight a b) :
    pairing X X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [pairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm
private theorem pairing_nonneg {a b : ℕ} (X : Weight a b) : 0 ≤ pairing X X := by
  rw [pairing_self]
  positivity
private def filterResidual (q : ℝ) (A : Weight n n) (G : Weight k n) : Weight n n :=
  Gᵀ * G - q • A
private theorem filterResidual_symm (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    (filterResidual q A G).IsSymm := by
  change _ᵀ = _
  simp only [filterResidual, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, hA.eq]
noncomputable def filterPotential (q : ℝ) (A : Weight n n) (G : Weight k n) : ℝ :=
  Matrix.trace (filterResidual q A G * filterResidual q A G) / 4
def filterGradient (q : ℝ) (A : Weight n n) (G : Weight k n) : Weight k n :=
  G * filterResidual q A G
private theorem four_filterPotential (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    4 * filterPotential q A G = pairing (filterResidual q A G) (filterResidual q A G) := by
  rw [filterPotential, pairing, (filterResidual_symm q hA G).eq]
  ring
private theorem hasDerivWithinAt_filterPotential {q : ℝ} {A : Weight n n} (hA : A.IsSymm)
    {G : ℝ → Weight k n} {J : Weight k n} {s : Set ℝ} {u : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun x => G x i j) (J i j) s u) :
    HasDerivWithinAt (fun x => filterPotential q A (G x))
      (pairing (filterGradient q A (G u)) J) s u := by
  let B := fun x => filterResidual q A (G x)
  let dB := Jᵀ * G u + (G u)ᵀ * J
  have hBt : (B u)ᵀ = B u := (filterResidual_symm q hA (G u)).eq
  have hdB (i j : Fin n) : HasDerivWithinAt (fun x => B x i j) (dB i j) s u :=
    (hasDerivWithinAt_matrix_mul_apply (X := fun x => (G x)ᵀ) (X' := Jᵀ)
      (fun a b => hd b a) hd i j).sub_const ((q • A) i j)
  have hBB : HasDerivWithinAt (fun x => Matrix.trace (B x * B x))
      (Matrix.trace (dB * B u + B u * dB)) s u :=
    HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hasDerivWithinAt_matrix_mul_apply hdB hdB i i
  have hTrace : Matrix.trace (B u * (Jᵀ * G u)) = Matrix.trace (B u * ((G u)ᵀ * J)) := by
    rw [← Matrix.trace_transpose (B u * (Jᵀ * G u)), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hBt, Matrix.trace_mul_comm]
  convert hBB.div_const 4 using 1
  change Matrix.trace ((G u * B u)ᵀ * J) = Matrix.trace (dB * B u + B u * dB) / 4
  rw [Matrix.transpose_mul, hBt, Matrix.mul_assoc, Matrix.trace_add,
    Matrix.trace_mul_comm dB (B u)]
  simp only [dB, Matrix.mul_add, Matrix.trace_add, hTrace]
  ring
theorem IsSolution.hasDerivWithinAt_filter_potential {τ : ℝ} (hτ : 0 < τ) {A C : Weight n n}
    (hA : A.IsSymm) (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    {u : ℝ} (hu : 1 ≤ u) :
    let K := scaledInverse τ M u
    let G := weightedFilters τ C W M
    let H := filterGradient (2 * τ) A (G u)
    HasDerivWithinAt (fun x => filterPotential (2 * τ) A (G x))
      (-pairing H (K * H) + ((1 - 2 * τ) * u⁻¹) * pairing H (G u)) (Ici 1) u := by
  dsimp only
  let K := scaledInverse τ M u
  let G := weightedFilters τ C W M
  let H := filterGradient (2 * τ) A (G u)
  have hRhs : K * G u * ((2 * τ) • A - (G u)ᵀ * G u) = -(K * H) := by
    simp only [H, filterGradient, filterResidual, Matrix.mul_assoc, ← Matrix.mul_neg, neg_sub]
  have hd := hasDerivWithinAt_filterPotential (q := 2 * τ) hA
    (h.hasDerivWithinAt_compactification hτ hC hCs hu).2
  change HasDerivWithinAt (fun x => filterPotential (2 * τ) A (G x))
    (pairing H (K * G u * ((2 * τ) • A - (G u)ᵀ * G u) + ((1 - 2 * τ) * u⁻¹) • G u)) (Ici 1) u at hd
  simpa only [hRhs, pairing_add, pairing_neg, pairing_smul] using hd
private theorem pairing_sub_left {a b : ℕ} (X Y Z : Weight a b) :
    pairing (X - Y) Z = pairing X Z - pairing Y Z := by
  simp only [pairing, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
private theorem pairing_smul_left {a b : ℕ} (c : ℝ) (X Y : Weight a b) :
    pairing (c • X) Y = c * pairing X Y := by
  simp only [pairing, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
private theorem pairing_self_sub {a b : ℕ} (X Y : Weight a b) :
    pairing (X - Y) (X - Y) = pairing X X - 2 * pairing X Y + pairing Y Y := by
  simp only [pairing_sub, pairing_sub_left, pairing_comm Y X]
  ring
private theorem pairing_one (X : Weight n n) : pairing X 1 = Matrix.trace X := by
  rw [pairing, Matrix.mul_one, Matrix.trace_transpose]
private theorem pairing_identity : pairing (1 : Weight n n) 1 = (n : ℝ) := by
  rw [pairing_one, Matrix.trace_one, Fintype.card_fin]
theorem trace_psd_nonneg {a : ℕ} {P : Weight a a} (hP : P.PosSemidef) : 0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hP.2 (Pi.single i 1)
private theorem inverse_floor_of_frobenius_bound {M : Weight k k} (hM : M.PosDef)
    {B : ℝ} (hB : 0 ≤ B) (hSq : pairing M M ≤ B) :
    (M⁻¹ - (B + 1)⁻¹ • (1 : Weight k k)).PosSemidef := by
  let R := B + 1
  let e := hM.isHermitian.eigenvalues
  let U : Weight k k := hM.isHermitian.eigenvectorUnitary
  let E := Matrix.diagonal e
  let L := Matrix.diagonal fun i => (e i)⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hU' : U * star U = 1 := unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hCancel (X : Weight k k) : star U * (U * X) = X := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hSpec : M = U * E * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, E, e] using hM.isHermitian.spectral_theorem
  have hSquare : M * M = U * (E * E) * star U := by
    calc
      _ = (U * E * star U) * (U * E * star U) := congrArg₂ (· * ·) hSpec hSpec
      _ = _ := by simp only [Matrix.mul_assoc, hCancel]
  have hTrace : pairing M M = ∑ i, e i ^ 2 := by
    have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
    rw [pairing, hMs, hSquare, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    simp only [E, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  have he (i : Fin k) : 0 < e i := hM.eigenvalues_pos i
  have hle (i : Fin k) : e i ≤ R := by
    have hi : e i ^ 2 ≤ ∑ j, e j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
    rw [hTrace] at hSq
    dsimp only [R]
    nlinarith only [hi, hSq, sq_nonneg (e i - 1 / 2)]
  have hEL : E * L = 1 := by
    dsimp only [E, L]
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i => e i * (e i)⁻¹) = (1 : Fin k → ℝ) from funext (fun i => mul_inv_cancel₀ (he i).ne')]
    exact Matrix.diagonal_one
  have hmul : M * (U * L * star U) = 1 := by
    calc
      _ = (U * E * star U) * (U * L * star U) := congrArg (fun X => X * (U * L * star U)) hSpec
      _ = U * (E * L) * star U := by simp only [Matrix.mul_assoc, hCancel]
      _ = 1 := by rw [hEL, Matrix.mul_one, hU']
  have hInv : U * L * star U = M⁻¹ := by
    have hm := congrArg (fun X : Weight k k => M⁻¹ * X) hmul
    change M⁻¹ * (M * (U * L * star U)) = M⁻¹ * 1 at hm
    rwa [Matrix.nonsing_inv_mul_cancel_left M _ hM.det_pos.ne'.isUnit, Matrix.mul_one] at hm
  have hdiag : (Matrix.diagonal fun i => (e i)⁻¹ - R⁻¹).PosSemidef := by
    exact Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ((inv_le_inv₀ hR (he i)).mpr (hle i))
  have hdiag' : Matrix.diagonal (fun i => (e i)⁻¹ - R⁻¹) = L - R⁻¹ • (1 : Weight k k) := by
    dsimp only [L]
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hc := hdiag.mul_mul_conjTranspose_same U
  rwa [hdiag', ← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU', hInv] at hc
private theorem pairing_mul_floor {c : ℝ} {K : Weight k k}
    (h : (K - c • (1 : Weight k k)).PosSemidef) (H : Weight k n) :
    c * pairing H H ≤ pairing H (K * H) := by
  have hP := trace_psd_nonneg (h.conjTranspose_mul_mul_same H)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, pairing, Matrix.mul_assoc] using hP
private theorem filter_pairing_lower (q R : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    let L := pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A
    filterPotential q A G - L ≤ pairing (filterGradient q A G) G - R * pairing G G := by
  let B := filterResidual q A G
  let T := q • A
  let S := Gᵀ * G
  have hh : pairing (filterGradient q A G) G = pairing B S := by
    simp only [filterGradient, pairing, Matrix.transpose_mul, Matrix.mul_assoc, B,
      (filterResidual_symm q hA G).eq, S]
  have hBS : 2 * pairing B S = pairing B B + pairing S S - pairing T T := by
    change 2 * pairing (S - T) S = pairing (S - T) (S - T) + pairing S S - pairing T T
    rw [pairing_sub_left, pairing_self_sub, pairing_comm T S]
    ring
  have hm : pairing G G = Matrix.trace B + q * Matrix.trace A := by
    simp only [pairing, B, filterResidual, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]
  have hBI := pairing_nonneg (B - (2 * R) • (1 : Weight n n))
  rw [pairing_self_sub, pairing_smul, pairing_one, pairing_smul_left, pairing_smul, pairing_identity] at hBI
  have hphi := four_filterPotential q hA G
  change 4 * filterPotential q A G = pairing B B at hphi
  dsimp only
  change filterPotential q A G - (pairing T T / 2 + R ^ 2 * ↑n + R * q * Matrix.trace A) ≤ _
  rw [hh, hm]
  nlinarith only [hBS, hBI, hphi, pairing_nonneg S]
private theorem filter_potential_coercive (q : ℝ) {A : Weight n n} (hA : A.IsSymm) (G : Weight k n) :
    pairing G G ≤ 2 * filterPotential q A G + (n : ℝ) / 2 + q * Matrix.trace A := by
  let B := filterResidual q A G
  have hI := pairing_nonneg (B - (1 : Weight n n))
  rw [pairing_self_sub, pairing_one, pairing_identity] at hI
  have hm : pairing G G = Matrix.trace B + q * Matrix.trace A := by
    simp only [pairing, B, filterResidual, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel]
  have hphi : 4 * filterPotential q A G = pairing B B := four_filterPotential q hA G
  linarith only [hI, hm, hphi]
private theorem hasDerivAt_positive_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun y hy => by simp only [max_eq_left hy.le, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  · have heq (y : ℝ) : y⁻¹ * (max 0 y) ^ 2 = max 0 y := by
      rcases le_or_gt y 0 with hy | hy
      · simp only [max_eq_left hy, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · rw [max_eq_right hy.le, pow_two, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, max_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, smul_eq_mul, heq]
    have hc : Continuous (fun y : ℝ => max 0 y) := continuous_const.max continuous_id
    simpa only [max_self] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · rw [max_eq_right hx.le]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using (hasDerivAt_id x).pow 2
    exact hd.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => by
      change (max 0 y) ^ 2 = y ^ 2
      rw [max_eq_right hy.le])
private theorem upper_of_rate_nonpos_above {E J : ℝ → ℝ} {L : ℝ}
    (hE : ∀ u, 1 ≤ u → HasDerivWithinAt E (J u) (Ici 1) u)
    (hJ : ∀ u, 1 ≤ u → L < E u → J u ≤ 0) {u : ℝ} (hu : 1 ≤ u) :
    E u ≤ max L (E 1) := by
  let P := fun t => (max 0 (E t - L)) ^ 2
  let Jp := fun t => 2 * max 0 (E t - L) * J t
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivWithinAt P (Jp t) (Ici 1) t := by
    have hd := (hasDerivAt_positive_square (E t - L)).comp_hasDerivWithinAt t ((hE t ht).sub_const L)
    exact hd
  have hn (t : ℝ) (ht : 1 ≤ t) : Jp t ≤ 0 := by
    by_cases hL : L < E t
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (le_max_left _ _)) (hJ t ht hL)
    · simp only [Jp, max_eq_left (sub_nonpos.mpr (le_of_not_gt hL)), mul_zero, zero_mul, le_refl]
  have ha : AntitoneOn P (Ici 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))
  have hp := ha (show (1 : ℝ) ∈ Ici 1 from left_mem_Ici) hu hu
  have hmax : max 0 (E u - L) ≤ max 0 (E 1 - L) :=
    (sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).mp hp
  have hm : E u - L ≤ max 0 (E 1 - L) := (le_max_right _ _).trans hmax
  rcases le_or_gt (E 1) L with hL | hL
  · rw [max_eq_left hL]
    rw [max_eq_left (sub_nonpos.mpr hL)] at hm
    linarith only [hm]
  · rw [max_eq_right hL.le]
    rw [max_eq_right (sub_nonneg.mpr hL.le)] at hm
    linarith only [hm]
private theorem rate_nonpos_above {q R μ : ℝ} {A : Weight n n} (hA : A.IsSymm)
    (hq : 0 ≤ q) (hR : 0 < R) (hμ : 0 ≤ μ) (G : Weight k n) {K : Weight k k}
    (hK : (K - (μ / R) • (1 : Weight k k)).PosSemidef)
    (hE : pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A ≤ filterPotential q A G) :
    let H := filterGradient q A G
    (-pairing H (K * H) + ((1 - q) * μ) * pairing H G ≤ 0) := by
  let H := filterGradient q A G
  have hp : R * pairing G G ≤ pairing H G := by
    have hv := filter_pairing_lower q R hA G
    change filterPotential q A G - _ ≤ pairing H G - R * pairing G G at hv
    linarith only [hE, hv]
  have hHG : 0 ≤ pairing H G := (mul_nonneg hR.le (pairing_nonneg G)).trans hp
  have hYoung := pairing_nonneg (H - R • G)
  rw [pairing_self_sub, pairing_smul, pairing_smul_left, pairing_smul] at hYoung
  have hD : R * pairing H G ≤ pairing H H := by
    nlinarith only [hYoung, mul_le_mul_of_nonneg_left hp hR.le]
  have hfloor := (mul_le_mul_of_nonneg_left hD (div_nonneg hμ hR.le)).trans (pairing_mul_floor hK H)
  have hc : (μ / R) * (R * pairing H G) = μ * pairing H G := by
    field_simp
    ring
  rw [hc] at hfloor
  have hCoeff : (1 - q) * μ ≤ μ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith only [hq]) hμ
  have hd := mul_le_mul_of_nonneg_right hCoeff hHG
  dsimp only
  change -pairing H (K * H) + ((1 - q) * μ) * pairing H G ≤ 0
  linarith only [hfloor, hd]
theorem IsSolution.uniform_weightedFilters_sq_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A C : Weight n n} (hA : A.PosSemidef) (hC : C * C = A) (hCs : C.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, 1 ≤ u → ∑ i, ∑ j, weightedFilters τ C W M u i j ^ 2 ≤ B := by
  obtain ⟨B, hB, hMbound⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  let R := B + 1
  let q := 2 * τ
  let G := weightedFilters τ C W M
  let K := scaledInverse τ M
  let E := fun u => filterPotential q A (G u)
  let L := pairing (q • A) (q • A) / 2 + R ^ 2 * (n : ℝ) + R * q * Matrix.trace A
  let H := fun u => filterGradient q A (G u)
  let J := fun u => -pairing (H u) (K u * H u) + ((1 - q) * u⁻¹) * pairing (H u) (G u)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hd (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt E (J u) (Ici 1) u :=
    h.hasDerivWithinAt_filter_potential hτ hAs hC hCs hu
  have hJ (u : ℝ) (hu : 1 ≤ u) (he : L < E u) : J u ≤ 0 := by
    let t := originalTime τ u
    have ht : 0 ≤ t := mul_nonneg hτ.le (Real.log_nonneg hu)
    have hInv : 0 ≤ u⁻¹ := inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans hu)
    have hM : pairing (M t) (M t) ≤ B := by
      rw [pairing_self]
      exact (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hMbound t ht)
    have hLow := psd_scale (inverse_floor_of_frobenius_bound (h t ht).1 hB hM) hInv
    have hFloor : (K u - (u⁻¹ / R) • (1 : Weight k k)).PosSemidef := by
      simpa only [smul_sub, smul_smul, div_eq_mul_inv, R, K, scaledInverse, t] using hLow
    exact rate_nonpos_above hAs hq hR hInv (G u) hFloor he.le
  let U := 2 * max L (E 1) + (n : ℝ) / 2 + q * Matrix.trace A
  refine ⟨|U|, abs_nonneg _, fun u hu => ?_⟩
  have he := upper_of_rate_nonpos_above hd hJ hu
  rw [← pairing_self]
  change pairing (G u) (G u) ≤ |U|
  apply le_trans _ (le_abs_self U)
  have hh := filter_potential_coercive q hAs (G u)
  change pairing (G u) (G u) ≤ 2 * E u + (n : ℝ) / 2 + q * Matrix.trace A at hh
  dsimp only [U]
  linarith only [hh, he]
private theorem entry_sq_le_sum {a b : ℕ} (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 := by
  have h : X i j ^ 2 ≤ ∑ m, X i m ^ 2 := Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)
  apply h.trans
  exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m)) (Finset.mem_univ i)
private def matrixBox {a b : ℕ} (L U : Weight a b) : Set (Weight a b) :=
  {X | ∀ i j, X i j ∈ Icc (L i j) (U i j)}
private theorem isCompact_matrixBox {a b : ℕ} (L U : Weight a b) : IsCompact (matrixBox L U) := by
  have h : matrixBox L U = univ.pi (fun i => univ.pi (fun j => Icc (L i j) (U i j))) := by
    ext X
    change (∀ i j, X i j ∈ Icc (L i j) (U i j)) ↔
      (∀ i ∈ (univ : Set (Fin a)), ∀ j ∈ (univ : Set (Fin b)), X i j ∈ Icc (L i j) (U i j))
    simp only [mem_univ, true_implies]
  rw [h]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
private def scaledProductRate (q : ℝ) (A : Weight n n) (K : Weight k k) (G : Weight k n) (μ : ℝ) : ℝ :=
  let dK := -(K * G * Gᵀ * K)
  let dG := K * G * (q • A - Gᵀ * G) + ((1 - q) * μ) • G
  2 * pairing (K * G) (dK * G + K * dG)
private theorem eventual_scaledProductRate_bound {q : ℝ} {A : Weight n n} {K : ℝ → Weight k k}
    {G : ℝ → Weight k n} {Klimit : Weight k k} (hK : Tendsto K atTop (𝓝 Klimit))
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ u, 1 ≤ u → ∑ i, ∑ j, G u i j ^ 2 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ u in atTop, |scaledProductRate q A (K u) (G u) u⁻¹| ≤ L := by
  let S := matrixBox (fun i j => Klimit i j - 1) (fun i j => Klimit i j + 1)
  let T := matrixBox (fun _ _ => -(B + 1)) (fun _ _ => B + 1) (a := k) (b := n)
  let X := (S ×ˢ T) ×ˢ Icc (0 : ℝ) 1
  let f := fun x : (Weight k k × Weight k n) × ℝ => |scaledProductRate q A x.1.1 x.1.2 x.2|
  have hk : ∀ᶠ u in atTop, K u ∈ S := by
    change ∀ᶠ u in atTop, ∀ i j, K u i j ∈ Icc (Klimit i j - 1) (Klimit i j + 1)
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hK) i)) j).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  have hg (u : ℝ) (hu : 1 ≤ u) : G u ∈ T := by
    intro i j
    have hsq := (entry_sq_le_sum (G u) i j).trans (hG u hu)
    apply abs_le.mp
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsq, hB, sq_nonneg B]
  have hall : ∀ᶠ u in atTop, ((K u, G u), u⁻¹) ∈ X := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hk] with u hu hk
    exact ⟨⟨hk, hg u hu⟩, ⟨inv_nonneg.mpr (zero_le_one.trans hu), inv_le_one_of_one_le₀ hu⟩⟩
  have hcompact : IsCompact X :=
    ((isCompact_matrixBox _ _).prod (isCompact_matrixBox _ _)).prod isCompact_Icc
  have hnonempty : X.Nonempty := by
    obtain ⟨u, hu⟩ := hall.exists
    exact ⟨_, hu⟩
  have hf : Continuous f := by
    dsimp only [f, scaledProductRate, pairing]
    fun_prop
  obtain ⟨x, _, hx⟩ := hcompact.exists_isMaxOn hnonempty hf.continuousOn
  refine ⟨f x + 1, by dsimp only [f]; positivity, ?_⟩
  exact hall.mono fun u hu => ((isMaxOn_iff.mp hx) _ hu).trans (le_add_of_nonneg_right zero_le_one)
private theorem hasDerivWithinAt_pairing_self {a b : ℕ} {X : ℝ → Weight a b} {J : Weight a b}
    {s : Set ℝ} {u : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun t => X t i j) (J i j) s u) :
    HasDerivWithinAt (fun t => pairing (X t) (X t)) (2 * pairing (X u) J) s u := by
  have hTrace : HasDerivWithinAt (fun t => pairing (X t) (X t))
      (Matrix.trace (Jᵀ * X u + (X u)ᵀ * J)) s u :=
    HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
      hasDerivWithinAt_matrix_mul_apply (X := fun t => (X t)ᵀ) (X' := Jᵀ) (fun a b => hd b a) hd i i
  convert hTrace using 1
  rw [Matrix.trace_add, ← pairing, ← pairing, pairing_comm J (X u)]
  ring
private theorem tendsto_nonneg_dissipation {f J E : ℝ → ℝ} {Elimit : ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivWithinAt f (J t) (Ici 1) t)
    (hf_nonneg : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hE : ∀ t, 1 ≤ t → HasDerivWithinAt E (-f t) (Ici 1) t)
    (hElimit : Tendsto E atTop (𝓝 Elimit))
    (hBound : ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in atTop, |J t| ≤ L) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL, hbound⟩ := hBound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * L)
  let d := (ε / 2) * δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hLδ : L * δ = ε / 2 := by dsimp only [δ]; field_simp; ring
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hElimit (d / 4) (by positivity)
  refine ⟨max 1 (max T S), fun u hu => ?_⟩
  have hu₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have huT : T ≤ u := (le_max_left T S).trans ((le_max_right _ _).trans hu)
  have huS : S ≤ u := (le_max_right T S).trans ((le_max_right _ _).trans hu)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg u hu₁)]
  by_contra! hfBad
  have hset : Icc u (u + δ) ⊆ Ici (1 : ℝ) := fun x hx => hu₁.trans hx.1
  have hlow (x : ℝ) (hx : x ∈ Icc u (u + δ)) : ε / 2 ≤ f x := by
    have habs := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hf t (hset ht)).mono hset)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hT t (huT.trans ht.1)) x hx
    rw [Real.norm_eq_abs] at habs
    have hdiff : x - u ≤ δ := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hx.2)
    have hup := (mul_le_mul_of_nonneg_left hdiff hL.le).trans_eq hLδ
    have hab := (abs_le.mp (habs.trans hup)).1
    linarith only [hab, hfBad]
  let P := fun t => E t + (ε / 2) * t
  have hP (x : ℝ) (hx : x ∈ Icc u (u + δ)) :
      HasDerivWithinAt P (-f x + ε / 2) (Icc u (u + δ)) x := by
    simpa only [mul_one] using ((hE x (hset hx)).mono hset).add
      (((hasDerivAt_id x).const_mul (ε / 2)).hasDerivWithinAt)
  have hp : AntitoneOn P (Icc u (u + δ)) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x hx => (hP x hx).continuousWithinAt)
    (fun x hx => (hP x (interior_subset hx)).mono interior_subset)
    (fun x hx => by linarith only [hlow x (interior_subset hx)])
  have huv : u ≤ u + δ := le_add_of_nonneg_right hδ.le
  have hdiff := hp (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hgap : d ≤ E u - E (u + δ) := by
    change E (u + δ) + ε / 2 * (u + δ) ≤ E u + ε / 2 * u at hdiff
    dsimp only [d]
    linarith only [hdiff]
  have hnear := hS u huS
  have hnear' := hS (u + δ) (huS.trans huv)
  rw [Real.dist_eq, abs_lt] at hnear hnear'
  linarith only [hgap, hnear.2, hnear'.1, hd]
theorem IsSolution.scaledInverse_mul_weightedFilters_tendsto_zero {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    Tendsto (fun u => scaledInverse τ M u * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let K := scaledInverse τ M
  let G := weightedFilters τ C W M
  let f := fun u => pairing (K u * G u) (K u * G u)
  let E := fun u => Matrix.trace (K u)
  let J := fun u => scaledProductRate (2 * τ) A (K u) (G u) u⁻¹
  obtain ⟨Klimit, _, hK, _⟩ := h.scaledInverse_tendsto hτ hA
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hE : Tendsto E atTop (𝓝 (Matrix.trace Klimit)) :=
    (continuous_id.matrix_trace.tendsto Klimit).comp hK
  have hf (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt f (J u) (Ici 1) u := by
    obtain ⟨hK', hG'⟩ := h.hasDerivWithinAt_compactification hτ hC hCs hu
    exact hasDerivWithinAt_pairing_self (hasDerivWithinAt_matrix_mul_apply hK' hG')
  have he (u : ℝ) (hu : 1 ≤ u) : HasDerivWithinAt E (-f u) (Ici 1) u := by
    simpa only [f, pairing_self] using h.hasDerivWithinAt_trace_scaledInverse hτ hC hCs hu
  have hJ : ∃ L : ℝ, 0 < L ∧ ∀ᶠ u in atTop, |J u| ≤ L := eventual_scaledProductRate_bound hK hB hG
  have hf_lim := tendsto_nonneg_dissipation hf (fun u _ => pairing_nonneg (K u * G u)) he hE hJ
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu⟩ := Metric.tendsto_atTop.1 hf_lim (ε ^ 2) (by positivity)
  refine ⟨u, fun t ht => ?_⟩
  change dist ((K t * G t) i j) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have hf_small := hu t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pairing_nonneg (K t * G t))] at hf_small
  have hentry := entry_sq_le_sum (K t * G t) i j
  rw [← pairing_self] at hentry
  exact abs_lt_of_sq_lt_sq (hentry.trans_lt hf_small) hε.le
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
theorem entry_sq_le_frobenius_sq {a b : ℕ} (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 := by
  have h : X i j ^ 2 ≤ ∑ m, X i m ^ 2 :=
    Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m))
    (Finset.mem_univ i))
private theorem entry_abs_le_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∑ i, ∑ j, X i j ^ 2 ≤ B) (i : Fin a) (j : Fin b) : |X i j| ≤ B + 1 := by
  have hsq := (entry_sq_le_frobenius_sq X i j).trans hX
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hsq, hB, sq_nonneg B]
private theorem boundedUnder_matrix_entry {a b : ℕ} {G : ℝ → Weight a b} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ u, 1 ≤ u → ∑ i, ∑ j, G u i j ^ 2 ≤ B) (i : Fin a) (j : Fin b) :
    IsBoundedUnder (· ≤ ·) atTop (fun u => ‖G u i j‖) := by
  refine ⟨B + 1, (eventually_ge_atTop (1 : ℝ)).mono fun u hu => ?_⟩
  simpa only [Real.norm_eq_abs] using entry_abs_le_of_frobenius_sq (G u) hB (hG u hu) i j
private theorem tendsto_matrix_mul_zero_of_entry_bounds {a b c : ℕ} {X : ℝ → Weight a b}
    {Y : ℝ → Weight b c} (hX : Tendsto X atTop (𝓝 0))
    (hY : ∀ i j, IsBoundedUnder (· ≤ ·) atTop (fun u => ‖Y u i j‖)) :
    Tendsto (fun u => X u * Y u) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  have hentry (l : Fin b) : Tendsto (fun u => X u i l) atTop (𝓝 0) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hX) i)) l
  simpa only [Finset.sum_const_zero] using (tendsto_finset_sum Finset.univ fun l _ =>
    (hentry l).zero_mul_isBoundedUnder_le (hY l j))
theorem IsSolution.limitScaledInverse_mul_weightedFilters_tendsto_zero {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) :
    Tendsto (fun u => Klimit * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let K := scaledInverse τ M
  let G := weightedFilters τ C W M
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hdiff : Tendsto (fun u => Klimit - K u) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => Klimit) atTop (𝓝 Klimit) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hK
  have hproduct : Tendsto (fun u => (Klimit - K u) * G u) atTop (𝓝 0) :=
    tendsto_matrix_mul_zero_of_entry_bounds hdiff (boundedUnder_matrix_entry hB hG)
  have hKG := h.scaledInverse_mul_weightedFilters_tendsto_zero hτ hhalf hA hC hCs
  have hsum := hKG.add hproduct
  change Tendsto (fun u => K u * G u + (Klimit - K u) * G u) atTop (𝓝 (0 + 0)) at hsum
  have heq (u : ℝ) : K u * G u + (Klimit - K u) * G u = Klimit * G u := by
    rw [← Matrix.add_mul, add_comm (K u), sub_add_cancel]
  simpa only [heq, zero_add] using hsum
private theorem projection_square_bound (U : Weight k d) {K : Weight k k} {κ : ℝ} (hκ : 0 < κ)
    (hU : (K - κ • (U * Uᵀ)).PosSemidef) (G : Weight k n) (i : Fin d) (j : Fin n) :
    κ * ((Uᵀ * G) i j) ^ 2 ≤ ∑ l, G l j * (K * G) l j := by
  let x : Fin k → ℝ := fun l => G l j
  let y := Uᵀ *ᵥ x
  have hid : dotProduct x ((U * Uᵀ) *ᵥ x) = dotProduct y y := by
    have hvec : x ᵥ* U = Uᵀ *ᵥ x := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  have hmul : κ * dotProduct y y ≤ dotProduct x (K *ᵥ x) := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hid] using hU.2 x
  have hsum : y i ^ 2 ≤ dotProduct y y := by
    simp only [dotProduct, ← pow_two]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (y a)) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hsum hκ.le).trans hmul
theorem IsSolution.rangeFrame_transpose_mul_weightedFilters_tendsto_zero {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosSemidef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (U : Weight k d) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef) :
    Tendsto (fun u => Uᵀ * weightedFilters τ C W M u) atTop (𝓝 0) := by
  let G := weightedFilters τ C W M
  obtain ⟨B, hB, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA hC hCs
  have hp := h.limitScaledInverse_mul_weightedFilters_tendsto_zero hτ hhalf hA hC hCs hK
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hpair : Tendsto (fun u => ∑ l, G u l j * (Klimit * G u) l j) atTop (𝓝 0) := by
    have hentry (l : Fin k) : Tendsto (fun u => (Klimit * G u) l j) atTop (𝓝 0) :=
      (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hp) l)) j
    simpa only [Finset.sum_const_zero] using (tendsto_finset_sum Finset.univ fun l _ =>
      isBoundedUnder_le_mul_tendsto_zero (boundedUnder_matrix_entry hB hG l j) (hentry l))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < κ * ε ^ 2 := by positivity
  have hsmall := (tendsto_order.1 hpair).2 (κ * ε ^ 2) hε'
  obtain ⟨u, hu⟩ := eventually_atTop.1 hsmall
  refine ⟨u, fun t ht => ?_⟩
  change dist ((Uᵀ * G t) i j) 0 < ε
  rw [Real.dist_eq, sub_zero]
  apply abs_lt_of_sq_lt_sq _ hε.le
  exact (mul_lt_mul_iff_of_pos_left hκ).1 ((projection_square_bound U hκ hU (G t) i j).trans_lt (hu t ht))
private theorem factor_det_isUnit {A C : Weight n n} (hA : A.PosDef) (hC : C * C = A) : IsUnit C.det := by
  refine (isUnit_iff_ne_zero).mpr fun hzero => ?_
  have he := congrArg Matrix.det hC
  rw [Matrix.det_mul, hzero, zero_mul] at he
  exact hA.det_pos.ne' he.symm
theorem IsSolution.rangeFrame_transpose_mul_filters_tendsto_zero {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (U : Weight k d) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef) :
    Tendsto (fun t => Uᵀ * filters (W t) (M t)) atTop (𝓝 0) := by
  have hproj := h.rangeFrame_transpose_mul_weightedFilters_tendsto_zero hτ hhalf hκ hA.posSemidef hC hCs hK U hU
  have htime : Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)
  have hmul : Continuous (fun X : Weight d n => X * C⁻¹) := continuous_id.matrix_mul continuous_const
  have heq (t : ℝ) : (Uᵀ * weightedFilters τ C W M (Real.exp (t / τ))) * C⁻¹ = Uᵀ * filters (W t) (M t) := by
    rw [weightedFilters, originalTime_exp hτ.ne', ← Matrix.mul_assoc Uᵀ (filters (W t) (M t)) C,
      Matrix.mul_nonsing_inv_cancel_right C _ (factor_det_isUnit hA hC)]
  simpa only [Function.comp_def, Matrix.zero_mul, heq] using
    (hmul.tendsto (0 : Weight d n)).comp (hproj.comp htime)
theorem matrix_entry_abs_mul_le {a b c : ℕ} {X : Weight a b} {Y : Weight b c} {p q : ℝ}
    (hX : ∀ i j, |X i j| ≤ p) (hY : ∀ i j, |Y i j| ≤ q) (i : Fin a) (j : Fin c) :
    |(X * Y) i j| ≤ (b : ℝ) * (p * q) := by
  rw [Matrix.mul_apply]
  calc
    |∑ l, X i l * Y l j| ≤ ∑ l, |X i l * Y l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin b, p * q := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hX i l) (hY l j) (abs_nonneg _) ((abs_nonneg _).trans (hX i l))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem fixed_matrix_entry_abs_bound {a b : ℕ} (X : Weight a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, |X i j| ≤ B := by
  refine ⟨∑ i, ∑ j, |X i j|, by positivity, fun i j => ?_⟩
  have h : |X i j| ≤ ∑ l, |X i l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (X i l)) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => abs_nonneg (X l m))
    (Finset.mem_univ i))
theorem IsSolution.uniform_filter_entry_bound {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ i j, |filters (W t) (M t) i j| ≤ B := by
  let C := hA.posSemidef.sqrt
  obtain ⟨hCs, hC⟩ := covariance_sqrt_factor hA.posSemidef
  obtain ⟨A₀, hA₀, hG⟩ := h.uniform_weightedFilters_sq_bound hτ hhalf hA.posSemidef hC hCs
  obtain ⟨B, hB, hBnd⟩ := fixed_matrix_entry_abs_bound C⁻¹
  refine ⟨(n : ℝ) * ((A₀ + 1) * B), by positivity, fun t ht i j => ?_⟩
  let u := Real.exp (t / τ)
  have hu : 1 ≤ u := by
    dsimp only [u]
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonneg ht hτ.le
  have heq : weightedFilters τ C W M u * C⁻¹ = filters (W t) (M t) := by
    dsimp only [weightedFilters, u]
    rw [originalTime_exp hτ.ne', Matrix.mul_nonsing_inv_cancel_right C _ (factor_det_isUnit hA hC)]
  rw [← heq]
  exact matrix_entry_abs_mul_le
    (entry_abs_le_of_frobenius_sq (weightedFilters τ C W M u) hA₀ (hG u hu)) hBnd i j
private theorem identity_scale_psd {a : ℕ} {c : ℝ} (hc : 0 ≤ c) : (c • (1 : Weight a a)).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · change _ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc ((Matrix.PosSemidef.one : (1 : Weight a a).PosSemidef).2 v)
theorem lateral_cap_of_frobenius_bound {M : Weight k k} (hM : M.PosDef) {B : ℝ}
    (hB : ∑ i, ∑ j, M i j ^ 2 ≤ B) : (((B + 1) : ℝ) • (1 : Weight k k) - M).PosSemidef := by
  let a := ∑ i, ∑ j, M i j ^ 2
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hGram : (a • (1 : Weight k k) - M * M).PosSemidef := by
    simpa only [hMs, a] using gram_le_frobenius_sq M
  have hs := Matrix.posSemidef_self_mul_conjTranspose (M - 1)
  rw [Matrix.conjTranspose_sub, hM.isHermitian.eq, Matrix.conjTranspose_one] at hs
  have hsum := ((hGram.add (identity_scale_psd (sub_nonneg.mpr hB))).add hs).add hM.posSemidef
  change ((a • (1 : Weight k k) - M * M) + (B - a) • 1 + (M - 1) * (M - 1) + M).PosSemidef at hsum
  have he : (a • (1 : Weight k k) - M * M) + (B - a) • 1 + (M - 1) * (M - 1) + M =
      (B + 1) • 1 - M := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    module
  simpa only [he] using hsum
private theorem compressed_filter_residual (U : Weight k d) (V : Weight k r)
    (hproj : U * Uᵀ + V * Vᵀ = 1) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    compress V M * (Vᵀ * filters W M) - Vᵀ * W = -(Vᵀ * M * U * (Uᵀ * filters W M)) := by
  let F := filters W M
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hM.det_pos.ne'.isUnit
  have hsplit : Vᵀ * W = (Vᵀ * M * U) * (Uᵀ * F) + compress V M * (Vᵀ * F) := by
    calc
      _ = Vᵀ * (M * ((U * Uᵀ + V * Vᵀ) * F)) := by rw [hproj, Matrix.one_mul, hMF]
      _ = _ := by simp only [compress, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [hsplit]
  abel
theorem IsSolution.compressed_filter_residual_entry_bound {τ κ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hκ : 0 < κ) {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ i j,
      |((compress V (M t)) * (Vᵀ * filters (W t) (M t)) - Vᵀ * W t) i j| ≤
        B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ hhalf hA
  obtain ⟨B₂, hB₂, hUt⟩ := fixed_matrix_entry_abs_bound Uᵀ
  let b := B₀ + 1
  let L := (k : ℝ) * (B₂ * B₁)
  let R := Real.sqrt (b / κ)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨(d : ℝ) * (R * L), by positivity, fun t ht i j => ?_⟩
  have hM : (M t).PosDef := (h t ht).1
  have hB : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B₀ := by
    exact (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hM₀ t ht)
  have hcap : (b • (1 : Weight r r) - compress V (M t)).PosSemidef := by
    simpa only [b, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hB) V
  let e := Real.exp (-(t / (2 * τ)))
  have he : e ^ 2 = Real.exp (-(t / τ)) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp [hτ.ne']
    ring
  have hcross (i : Fin r) (j : Fin d) : |(Vᵀ * M t * U) i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR (Real.exp_pos _).le)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), he]
    have hsq := h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j
    exact hsq.trans_eq (by ring)
  have hUF (i : Fin d) (j : Fin n) : |(Uᵀ * filters (W t) (M t)) i j| ≤ L :=
    matrix_entry_abs_mul_le hUt (hF t ht) i j
  rw [compressed_filter_residual U V hproj (W t) hM, Matrix.neg_apply, abs_neg]
  exact (matrix_entry_abs_mul_le hcross hUF i j).trans_eq (by change _ = (d : ℝ) * (R * L) * e; ring)
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
private theorem trace_transpose_mul_eq_sum {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (Xᵀ * Y) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
private theorem trace_pairing_sq_le {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (Xᵀ * Y) ^ 2 ≤ (∑ i, ∑ j, X i j ^ 2) * ∑ i, ∑ j, Y i j ^ 2 := by
  rw [trace_transpose_mul_eq_sum]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin a × Fin b))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simpa only [← Finset.univ_product_univ, Finset.sum_product] using h
theorem sylvester_gap_frobenius_sq {P N : Weight r r} (hP : P.IsSymm) (hN : N.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hfloor : (P - c • (1 : Weight r r)).PosSemidef) :
    (∑ i, ∑ j, ((N - P) i j) ^ 2) ≤ (∑ i, ∑ j, ((N * N - P * P) i j) ^ 2) / c ^ 2 := by
  let D := N - P
  let E := N * N - P * P
  let x := ∑ i, ∑ j, D i j ^ 2
  let y := ∑ i, ∑ j, E i j ^ 2
  have hD : Dᵀ = D := by
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    simp only [D, Matrix.transpose_sub, hNs, hP.eq]
  have hE : E = N * D + D * P := by
    dsimp only [E, D]
    noncomm_ring
  have hcyc : Matrix.trace (Dᵀ * (D * P)) = Matrix.trace (Dᵀ * P * D) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle Dᵀ D P, Matrix.trace_mul_cycle P Dᵀ D, hD]
  have htrace : Matrix.trace (Dᵀ * E) = Matrix.trace (Dᵀ * N * D) + Matrix.trace (Dᵀ * P * D) := by
    rw [hE, Matrix.mul_add, Matrix.trace_add, hcyc, ← Matrix.mul_assoc]
  have hNtr : 0 ≤ Matrix.trace (Dᵀ * N * D) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_psd_nonneg (hN.conjTranspose_mul_mul_same D)
  have hPtr := trace_psd_nonneg (hfloor.conjTranspose_mul_mul_same D)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, trace_transpose_mul_eq_sum, ← pow_two] at hPtr
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hlow : c * x ≤ Matrix.trace (Dᵀ * E) := by
    change 0 ≤ _ - c * x at hPtr
    linarith only [htrace, hNtr, hPtr]
  have hcs : Matrix.trace (Dᵀ * E) ^ 2 ≤ x * y := trace_pairing_sq_le D E
  change x ≤ y / c ^ 2
  by_cases hxz : x = 0
  · rw [hxz]
    positivity
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hxz)
    have hsq := (pow_le_pow_left₀ (mul_nonneg hc.le hx) hlow 2).trans hcs
    apply (le_div_iff₀ (pow_pos hc 2)).2
    apply (mul_le_mul_iff_of_pos_right hxp).1
    calc
      x * c ^ 2 * x = (c * x) ^ 2 := by ring
      _ ≤ x * y := hsq
      _ = y * x := mul_comm _ _
theorem compressed_square_eq (U : Weight k d) (V : Weight k r)
    (hproj : U * Uᵀ + V * Vᵀ = 1) {M : Weight k k} (hM : M.IsSymm) :
    compress V (M * M) = compress V M * compress V M + (Vᵀ * M * U) * (Vᵀ * M * U)ᵀ := by
  calc
    _ = Vᵀ * M * (V * Vᵀ + U * Uᵀ) * M * V := by
      rw [add_comm (V * Vᵀ), hproj, Matrix.mul_one, compress, Matrix.mul_assoc Vᵀ M M]
    _ = _ := by
      simp only [compress, Matrix.transpose_mul, hM.eq, Matrix.transpose_transpose,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
theorem square_floor_of_floor {P : Weight r r} {c : ℝ} (hc : 0 < c)
    (hP : (P - c • (1 : Weight r r)).PosSemidef) :
    (P * P - c ^ 2 • (1 : Weight r r)).PosSemidef := by
  let L := P - c • (1 : Weight r r)
  have hL : Lᴴ = L := hP.isHermitian.eq
  have hSq := Matrix.posSemidef_self_mul_conjTranspose L
  rw [hL] at hSq
  have hp := hSq.add (psd_scale hP (show 0 ≤ 2 * c by positivity))
  change (L * L + (2 * c) • L).PosSemidef at hp
  have he : L * L + (2 * c) • L = P * P - c ^ 2 • (1 : Weight r r) := by
    simp only [L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    module
  rwa [he] at hp
theorem posDef_of_square_floor {N : Weight r r} (hN : N.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef) : N.PosDef := by
  refine ⟨hN.1, fun v hv => ?_⟩
  by_contra! hneg
  have hzero := le_antisymm hneg (hN.2 v)
  have hmul := (hN.dotProduct_mulVec_zero_iff v).mp hzero
  have hp := hfloor.2 v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, hmul,
    Matrix.mulVec_zero, dotProduct_zero, zero_sub] at hp
  have hself : 0 < dotProduct v v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) ?_
    exact Ne.symm (mt dotProduct_self_eq_zero.mp hv)
  exact (not_lt_of_ge hp) (neg_neg_of_pos (mul_pos (pow_pos hc 2) hself))
theorem inverse_entry_le_of_square_floor {N : Weight r r} (hN : N.PosDef) {c : ℝ} (hc : 0 < c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef) (i j : Fin r) : |N⁻¹ i j| ≤ c⁻¹ := by
  let J := N⁻¹
  have hJh : Jᴴ = J := hN.inv.isHermitian.eq
  have hJs : Jᵀ = J := by simpa using hJh
  have hdet := hN.det_pos.ne'.isUnit
  have hId : J * (N * N) * J = 1 := by
    exact (congrArg (fun M : Weight r r => M * N⁻¹) (Matrix.nonsing_inv_mul_cancel_left N N hdet)).trans
      (Matrix.mul_nonsing_inv N hdet)
  have hs : ((1 : Weight r r) - c ^ 2 • (J * J)).PosSemidef := by
    have hp := hfloor.conjTranspose_mul_mul_same J
    simpa only [hJh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hId] using hp
  have hdiag := hs.2 (Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, sub_nonneg] at hdiag
  have hGram : (J * J) j j = ∑ l, J l j ^ 2 := by
    calc
      _ = (Jᵀ * J) j j := by rw [hJs]
      _ = _ := by simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  rw [hGram] at hdiag
  have hentry : J i j ^ 2 ≤ ∑ l, J l j ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (J l j)) (Finset.mem_univ i)
  apply abs_le_of_sq_le_sq _ (inv_nonneg.mpr hc.le)
  rw [inv_pow, ← one_div (c ^ 2)]
  apply (le_div_iff₀ (pow_pos hc 2)).2
  change J i j ^ 2 * c ^ 2 ≤ 1
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hentry (sq_nonneg c)).trans hdiag
theorem square_root_sub_entry_le {P N : Weight r r} (hP : P.IsSymm) (hN : N.PosSemidef)
    {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hfloor : (P - c • (1 : Weight r r)).PosSemidef)
    (hgap : ∀ i j, |(N * N - P * P) i j| ≤ D) (i j : Fin r) :
    |(N - P) i j| ≤ (r : ℝ) * D / c := by
  have hsum : (∑ a, ∑ b, (N * N - P * P) a b ^ 2) ≤ (r : ℝ) ^ 2 * D ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, D ^ 2 := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => by
          rw [← sq_abs ((N * N - P * P) a b)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgap a b) 2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ∑ a, ∑ b, (N - P) a b ^ 2 := entry_sq_le_frobenius_sq (N - P) i j
    _ ≤ (∑ a, ∑ b, (N * N - P * P) a b ^ 2) / c ^ 2 :=
      sylvester_gap_frobenius_sq hP hN hc hfloor
    _ ≤ (r : ℝ) ^ 2 * D ^ 2 / c ^ 2 := div_le_div_of_nonneg_right hsum (sq_nonneg c)
    _ = _ := by ring
noncomputable def compressedGramRoot (V : Weight k r) (M : Weight k k) : Weight r r := by
  classical
  exact if h : (compress V (M * M)).PosSemidef then h.sqrt else 0
theorem compressedGramRoot_spec (V : Weight k r) {M : Weight k k} (hM : M.PosDef) :
    (compressedGramRoot V M).PosSemidef ∧
      compressedGramRoot V M * compressedGramRoot V M = compress V (M * M) := by
  have hSq : (M * M).PosSemidef := by
    simpa only [hM.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose M
  have hP := compress_posSemidef hSq V
  rw [compressedGramRoot, dif_pos hP]
  exact ⟨hP.posSemidef_sqrt, by simpa only [pow_two] using hP.sq_sqrt⟩
theorem IsSolution.eventually_compressedGramRoot_filter_error_of_floor {τ κ c : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) (hc : 0 < c)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1)
    (hfloor : ∀ᶠ t in atTop, (compress V (M t) - c • (1 : Weight r r)).PosSemidef) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let N := compressedGramRoot V (M t)
      N.PosDef ∧ ∀ i j,
        |(Vᵀ * filters (W t) (M t) - N⁻¹ * (Vᵀ * W t)) i j| ≤ B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ hhalf hA
  obtain ⟨B₂, hB₂, hVt⟩ := fixed_matrix_entry_abs_bound Vᵀ
  obtain ⟨B₃, hB₃, hres⟩ := h.compressed_filter_residual_entry_bound hτ hhalf hκ hA hdom U V hU hV hproj
  let b := B₀ + 1
  let R := Real.sqrt (b / κ)
  let D := (r : ℝ) * ((d : ℝ) * R ^ 2) / c
  let Fcap := (k : ℝ) * (B₂ * B₁)
  let L := (r : ℝ) * (D * Fcap) + B₃
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hFcap : 0 ≤ Fcap := by dsimp only [Fcap]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨(r : ℝ) * (c⁻¹ * L), by positivity, ?_⟩
  filter_upwards [hfloor, eventually_ge_atTop (0 : ℝ)] with t hfloor ht
  let P := compress V (M t)
  let N := compressedGramRoot V (M t)
  let F := Vᵀ * filters (W t) (M t)
  let X := Vᵀ * W t
  let S := Vᵀ * M t * U
  let e := Real.exp (-(t / (2 * τ)))
  have hM := (h t ht).1
  have hMs : (M t).IsSymm := by simpa using hM.isHermitian.eq
  have hPs : P.IsSymm := by
    change Pᵀ = P
    simp only [P, compress, Matrix.transpose_mul, Matrix.transpose_transpose, hMs.eq, Matrix.mul_assoc]
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (by positivity)))
  have heSq : e ^ 2 ≤ e := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he₁ he₀
  have he : e ^ 2 = Real.exp (-(t / τ)) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp [hτ.ne']
    ring
  have hB : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B₀ :=
    (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hM₀ t ht)
  have hcap : (b • (1 : Weight r r) - P).PosSemidef := by
    simpa only [b, P, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hB) V
  have hcross (i : Fin r) (j : Fin d) : |S i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR he₀)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), he]
    exact (h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j).trans_eq (by ring)
  obtain ⟨hNp, hN2⟩ := compressedGramRoot_spec V hM
  have hN2 : N * N = P * P + S * Sᵀ := hN2.trans (compressed_square_eq U V hproj hMs)
  have hgap : N * N - P * P = S * Sᵀ := by rw [hN2]; abel
  have hNfloor : (N * N - c ^ 2 • (1 : Weight r r)).PosSemidef := by
    have hGram : (S * Sᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose S
    have hs := (square_floor_of_floor hc hfloor).add hGram
    have hs' : P * P - c ^ 2 • (1 : Weight r r) + S * Sᵀ = N * N - c ^ 2 • 1 := by rw [hN2]; abel
    rwa [hs'] at hs
  have hNp' := posDef_of_square_floor hNp hc hNfloor
  refine ⟨hNp', fun i j => ?_⟩
  have hMatGap (i j : Fin r) : |(N * N - P * P) i j| ≤ ((d : ℝ) * R ^ 2) * e ^ 2 := by
    rw [hgap]
    exact (matrix_entry_abs_mul_le hcross (fun a b => hcross b a) i j).trans_eq (by ring)
  have hDiff (i j : Fin r) : |(N - P) i j| ≤ D * e ^ 2 := by
    exact (square_root_sub_entry_le hPs hNp hc (by positivity) hfloor hMatGap i j).trans_eq
      (by dsimp only [D]; ring)
  have hFcap' (i : Fin r) (j : Fin n) : |F i j| ≤ Fcap :=
    matrix_entry_abs_mul_le hVt (hF t ht) i j
  have hNres (i : Fin r) (j : Fin n) : |(N * F - X) i j| ≤ L * e := by
    have hid : N * F - X = (N - P) * F + (P * F - X) := by rw [Matrix.sub_mul]; abel
    rw [hid, Matrix.add_apply]
    calc
      _ ≤ |((N - P) * F) i j| + |(P * F - X) i j| := abs_add_le _ _
      _ ≤ (r : ℝ) * ((D * e ^ 2) * Fcap) + B₃ * e :=
        add_le_add (matrix_entry_abs_mul_le hDiff hFcap' i j) (hres t ht i j)
      _ = ((r : ℝ) * (D * Fcap)) * e ^ 2 + B₃ * e := by ring
      _ ≤ ((r : ℝ) * (D * Fcap)) * e + B₃ * e :=
        add_le_add_right (mul_le_mul_of_nonneg_left heSq (by positivity)) _
      _ = L * e := by dsimp only [L]; ring
  have hId : F - N⁻¹ * X = N⁻¹ * (N * F - X) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left N F hNp'.det_pos.ne'.isUnit]
  change |(F - N⁻¹ * X) i j| ≤ (r : ℝ) * (c⁻¹ * L) * e
  rw [hId]
  exact (matrix_entry_abs_mul_le (inverse_entry_le_of_square_floor hNp' hc hNfloor) hNres i j).trans_eq
    (by ring)
theorem IsSolution.eventually_compressedGramRoot_filter_error {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let N := compressedGramRoot V (M t)
      N.PosDef ∧ ∀ i j,
        |(Vᵀ * filters (W t) (M t) - N⁻¹ * (Vᵀ * W t)) i j| ≤ B * Real.exp (-(t / (2 * τ))) := by
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDs : (defect τ (W 0) (M 0)).IsSymm := by
    change _ᵀ = _
    simp only [defect, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, hMs]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  have hc : 0 < τ * a := mul_pos hτ ha
  have hct : τ * a < 2 * τ * a := by nlinarith only [hc]
  have hfloor := h.eventually_compress_kernel_lower hτ hhalf ha.le hdn hct hAs hAfloor hD hK V hV hKV
  exact h.eventually_compressedGramRoot_filter_error_of_floor hτ hhalf hκ hc hA hdom U V hU hV hproj hfloor
theorem compressedGramRoot_sq_in_coordinates {τ : ℝ} (hε : 1 - 2 * τ ≠ 0)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    let X := Vᵀ * W
    let T := compress V (normalizedDefect τ W M)
    let N := compressedGramRoot V M
    (2 * τ) • (N * N) = X * Xᵀ - (1 - 2 * τ) • T := by
  dsimp only
  rw [(compressedGramRoot_spec V hM).2]
  have heq : (1 - 2 * τ) • compress V (normalizedDefect τ W M) = compress V (defect τ W M) := by
    calc
      _ = Vᵀ * ((1 - 2 * τ) • normalizedDefect τ W M) * V := by
        simp only [compress, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [smul_normalizedDefect hε W M, compress]
  rw [heq]
  simp only [compress, defect, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  module
end HebbianPCA
end
section
open Filter Set
open scoped Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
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
end
section
open Filter Metric Set
open scoped Matrix NNReal Topology
namespace HebbianPCA
variable {k n : ℕ}
def positiveClockCoordinates (k n : ℕ) : Set (ExtendedCoordinates k n) :=
  admissibleCoordinates k n ×ˢ Ioi 0
noncomputable def extendedInitialCoordinates (C : Weight n n) (z : ExtendedCoordinates k n) :
    ExtendedCoordinates k n :=
  let M := symOf z.1.2
  let W := Matrix.of z.1.1
  (encodeWeights (M⁻¹ * W * C) (z.2 • M⁻¹), z.2)
noncomputable def decodeExtendedInitial (C : Weight n n) (z : ExtendedCoordinates k n) :
    ExtendedCoordinates k n :=
  let K := symOf z.1.2
  let G := Matrix.of z.1.1
  let M := z.2 • K⁻¹
  (encodeWeights (M * G * C⁻¹) M, z.2)
theorem extendedInitialCoordinates_lateral (C : Weight n n) (z : ExtendedCoordinates k n) :
    symOf (extendedInitialCoordinates C z).1.2 = z.2 • (symOf z.1.2)⁻¹ := by
  change symOf (fun ij : UpperTriangular k => (z.2 • (symOf z.1.2)⁻¹) ij.1.1 ij.1.2) = _
  apply symOf_restrict_upper
  change (z.2 • (symOf z.1.2)⁻¹)ᵀ = z.2 • (symOf z.1.2)⁻¹
  rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, (symOf_isSymm z.1.2).eq]
theorem extendedInitialCoordinates_mapsTo (C : Weight n n) :
    MapsTo (extendedInitialCoordinates (k := k) C) (positiveClockCoordinates k n)
      (positiveClockCoordinates k n) := by
  intro z hz
  have hM : (symOf z.1.2).PosDef := hz.1
  change (symOf (extendedInitialCoordinates C z).1.2).PosDef ∧ 0 < z.2
  refine ⟨?_, hz.2⟩
  rw [extendedInitialCoordinates_lateral]
  refine ⟨?_, fun v hv => ?_⟩
  · change (z.2 • (symOf z.1.2)⁻¹)ᴴ = z.2 • (symOf z.1.2)⁻¹
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_nonsing_inv, (symOf_isSymm z.1.2).eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos hz.2 (hM.inv.2 v hv)
theorem decode_extendedInitialCoordinates {C : Weight n n} (hC : IsUnit C.det)
    {z : ExtendedCoordinates k n} (hz : z ∈ positiveClockCoordinates k n) :
    decodeExtendedInitial C (extendedInitialCoordinates C z) = z := by
  let M := symOf z.1.2
  let W := Matrix.of z.1.1
  have hM : M.PosDef := hz.1
  have hr : 0 < z.2 := hz.2
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hKinv : (z.2 • M⁻¹)⁻¹ = z.2⁻¹ • M := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
      Matrix.mul_nonsing_inv M hMd]
  have hMrecover : z.2 • (z.2 • M⁻¹)⁻¹ = M := by
    rw [hKinv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hWrecover : M * (M⁻¹ * W * C) * C⁻¹ = W := by
    rw [← Matrix.mul_assoc M (M⁻¹ * W) C, Matrix.mul_nonsing_inv_cancel_left M W hMd,
      Matrix.mul_nonsing_inv_cancel_right C W hC]
  have hG : Matrix.of (extendedInitialCoordinates C z).1.1 = M⁻¹ * W * C := rfl
  have hClock : (extendedInitialCoordinates C z).2 = z.2 := rfl
  unfold decodeExtendedInitial
  dsimp only
  rw [extendedInitialCoordinates_lateral, hG, hClock]
  change (encodeWeights ((z.2 • (z.2 • M⁻¹)⁻¹) * (M⁻¹ * W * C) * C⁻¹)
    (z.2 • (z.2 • M⁻¹)⁻¹), z.2) = z
  rw [hMrecover, hWrecover]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext ij
      exact dif_pos ij.2
  · rfl
section Smoothness
noncomputable local instance bundledExtendedInitializationMatrixInstance1 {m n : Type*} [Fintype m] [Fintype n] : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
noncomputable local instance bundledExtendedInitializationMatrixInstance2 {m n : Type*} [Fintype m] [Fintype n] : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
noncomputable local instance bundledExtendedInitializationMatrixInstance3 {m : Type*} [Fintype m] [DecidableEq m] : NormedRing (Matrix m m ℝ) := Matrix.frobeniusNormedRing
noncomputable local instance bundledExtendedInitializationMatrixInstance4 {m : Type*} [Fintype m] [DecidableEq m] : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedAlgebra
private def symOfLinear (k : ℕ) : (UpperTriangular k → ℝ) →ₗ[ℝ] Weight k k where
  toFun := symOf
  map_add' u v := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
  map_smul' c u := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
private theorem contDiff_read_lateral (k n : ℕ) :
    ContDiff ℝ 1 (fun z : ExtendedCoordinates k n => symOf z.1.2) :=
  (symOfLinear k).toContinuousLinearMap.contDiff.comp (contDiff_snd.comp contDiff_fst)
private theorem contDiff_read_feedforward (k n : ℕ) :
    ContDiff ℝ 1 (fun z : ExtendedCoordinates k n => Matrix.of z.1.1) := by
  let L : (Fin k → Fin n → ℝ) →L[ℝ] Weight k n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.comp (contDiff_fst.comp contDiff_fst)
private theorem contDiffAt_inverse_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Weight k k} {z : E} (hX : ContDiffAt ℝ 1 X z) (h : IsUnit (X z)) :
    ContDiffAt ℝ 1 (fun p => (X p)⁻¹) z := by
  obtain ⟨u, hu⟩ := h
  have hi : ContDiffAt ℝ 1 (fun M : Weight k k => M⁻¹) (X z) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse, ← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hi.comp z hX
private theorem contDiffAt_matrix_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {X : E → Weight a b} {Y : E → Weight b c} {z : E}
    (hX : ContDiffAt ℝ 1 X z) (hY : ContDiffAt ℝ 1 Y z) :
    ContDiffAt ℝ 1 (fun p => X p * Y p) z := by
  let L : Weight a b →L[ℝ] Weight b c →L[ℝ] Weight a c := (mulLinearMap ℝ).mkContinuous₂ 1
    (fun J K => by simpa only [one_mul] using Matrix.frobenius_norm_mul J K)
  have hL : ContDiffAt ℝ 1 L (X z) := L.contDiff.contDiffAt
  exact (hL.comp z hX).clm_apply hY
private theorem contDiffAt_encode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → Weight k n} {M : E → Weight k k} {z : E}
    (hW : ContDiffAt ℝ 1 W z) (hM : ContDiffAt ℝ 1 M z) :
    ContDiffAt ℝ 1 (fun p => encodeWeights (W p) (M p)) z := by
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    let L : Weight k n →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hL : ContDiffAt ℝ 1 L (W z) := L.contDiff.contDiffAt
    exact hL.comp z hW
  · refine contDiffAt_pi.mpr fun ij => ?_
    let L : Weight k k →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ ij.1.1 ij.1.2).toContinuousLinearMap
    have hL : ContDiffAt ℝ 1 L (M z) := L.contDiff.contDiffAt
    exact hL.comp z hM
theorem contDiffAt_extendedInitialCoordinates (C : Weight n n) {z : ExtendedCoordinates k n}
    (hz : z ∈ positiveClockCoordinates k n) : ContDiffAt ℝ 1 (extendedInitialCoordinates C) z := by
  have hPos : (symOf z.1.2).PosDef := hz.1
  have hInverse := contDiffAt_inverse_matrix (contDiff_read_lateral k n).contDiffAt hPos.isUnit
  have hFeed := (contDiff_read_feedforward k n).contDiffAt (x := z)
  have hFilter := contDiffAt_matrix_product (contDiffAt_matrix_product hInverse hFeed)
    (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ExtendedCoordinates k n => C) z)
  have hScaled := contDiffAt_snd.smul hInverse
  exact (contDiffAt_encode hFilter hScaled).prodMk contDiffAt_snd
theorem contDiffAt_decodeExtendedInitial (C : Weight n n) {z : ExtendedCoordinates k n}
    (hz : z ∈ positiveClockCoordinates k n) : ContDiffAt ℝ 1 (decodeExtendedInitial C) z := by
  have hPos : (symOf z.1.2).PosDef := hz.1
  have hInverse := contDiffAt_inverse_matrix (contDiff_read_lateral k n).contDiffAt hPos.isUnit
  have hM := contDiffAt_snd.smul hInverse
  have hW := contDiffAt_matrix_product (contDiffAt_matrix_product hM (contDiff_read_feedforward k n).contDiffAt)
    (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ExtendedCoordinates k n => C⁻¹) z)
  exact (contDiffAt_encode hW hM).prodMk contDiffAt_snd
end Smoothness
theorem extendedInitialCoordinates_locally_inverse_lipschitz {C : Weight n n} (hC : IsUnit C.det)
    {z : ExtendedCoordinates k n} (hz : z ∈ positiveClockCoordinates k n) :
    ∃ B : Set (ExtendedCoordinates k n), IsOpen B ∧ z ∈ B ∧ ∃ L : ℝ≥0,
      ∀ x ∈ B ∩ positiveClockCoordinates k n, ∀ y ∈ B ∩ positiveClockCoordinates k n,
        dist x y ≤ (L : ℝ) * dist (extendedInitialCoordinates C x) (extendedInitialCoordinates C y) := by
  have hTarget := extendedInitialCoordinates_mapsTo C hz
  obtain ⟨L, V, hV, hLip⟩ := (contDiffAt_decodeExtendedInitial C hTarget).exists_lipschitzOnWith
  have hPre : extendedInitialCoordinates C ⁻¹' V ∈ 𝓝 z :=
    (contDiffAt_extendedInitialCoordinates C hz).continuousAt hV
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨ball z δ, isOpen_ball, mem_ball_self hδ, L, fun x hx y hy => ?_⟩
  have h := hLip.dist_le_mul _ (hB hx.1) _ (hB hy.1)
  simpa only [decode_extendedInitialCoordinates hC hx.2, decode_extendedInitialCoordinates hC hy.2] using h
open MeasureTheory in
theorem extendedInitialCoordinates_null_preimage {C : Weight n n} (hC : IsUnit C.det)
    {Z : Set (ExtendedCoordinates k n)} (hZ : volume Z = 0) :
    volume (positiveClockCoordinates k n ∩ extendedInitialCoordinates C ⁻¹' Z) = 0 := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ExtendedCoordinates k n)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) (volume : Measure ℝ)
  exact null_preimage_on_of_locally_dist_le volume volume rfl
    (fun _ hz => extendedInitialCoordinates_locally_inverse_lipschitz hC hz) hZ
end HebbianPCA
end
section
open Filter Set
open scoped Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
theorem equilibrium_filter_identities {τ : ℝ} (hτ : 0 < τ) {A : Weight n n}
    {W : Weight k n} {M : Weight k k} (heq : IsEquilibrium τ A (W, M)) :
    filters W M * A = M * filters W M ∧ filters W M * (filters W M)ᵀ = 1 := by
  let F := filters W M
  have hM := heq.1
  have hdet := hM.det_pos.ne'.isUnit
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hdet
  have hFA : F * A = W := sub_eq_zero.mp ((smul_eq_zero.mp heq.2.1).resolve_left (by norm_num))
  have hInv : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hCov : M⁻¹ * W * A * Wᵀ * M⁻¹ = F * A * Fᵀ := by
    simp only [F, filters, Matrix.transpose_mul, hInv, Matrix.mul_assoc]
  have hMforce : F * A * Fᵀ = M := by
    rw [← hCov]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq.2.2).resolve_left (inv_ne_zero hτ.ne'))
  have hInvariant : F * A = M * F := hFA.trans hMF.symm
  have hGram : M * (F * Fᵀ) = M * 1 := by
    rw [← Matrix.mul_assoc, ← hInvariant, hMforce, Matrix.mul_one]
  rw [← Matrix.nonsing_inv_mul_cancel_left M (F * Fᵀ) hdet, hGram,
    Matrix.nonsing_inv_mul_cancel_left M _ hdet]
  exact ⟨hInvariant, rfl⟩
theorem exists_eigenvalue_crossing_of_nonprincipal_frame {A : Weight n n} (hA : A.IsSymm)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k) {M : Weight k k}
    (hM : M.PosDef) {F : Weight k n} (hFA : F * A = M * F) (hGram : F * Fᵀ = 1)
    (hwrong : Submodule.span ℝ (range fun i => F i) ≠ topSpace A c) :
    ∃ (w : Fin k → ℝ) (v : Fin n → ℝ) (σ ρ : ℝ),
      w ≠ 0 ∧ v ≠ 0 ∧ 0 < σ ∧ σ ≤ c ∧ c < ρ ∧
      M *ᵥ w = σ • w ∧ A *ᵥ v = ρ • v ∧ F *ᵥ v = 0 := by
  let L := Matrix.toLin' Fᵀ
  let S := LinearMap.range L
  have hS : S = Submodule.span ℝ (range fun i => F i) := by
    change LinearMap.range (Matrix.mulVecLin Fᵀ) = _
    rw [Matrix.range_mulVecLin]
    rfl
  have hFright (u : Fin k → ℝ) : F *ᵥ (Fᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hGram, Matrix.one_mulVec]
  have hInj : Function.Injective L :=
    (show Function.LeftInverse (fun v => F *ᵥ v) L from hFright).injective
  have hSdim : Module.finrank ℝ S = k := by
    rw [← (LinearEquiv.ofInjective L hInj).finrank_eq, Module.finrank_fin_fun]
  have hST : S ≠ topSpace A c := by simpa only [hS] using hwrong
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hAF : A * Fᵀ = Fᵀ * M := by
    simpa only [Matrix.transpose_mul, hA.eq, hMs] using congrArg Matrix.transpose hFA
  have hLift {u : Fin k → ℝ} {σ : ℝ} (hu : M *ᵥ u = σ • u) :
      A *ᵥ (Fᵀ *ᵥ u) = σ • (Fᵀ *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hAF, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  let e := hM.isHermitian.eigenvalues
  let b := hM.isHermitian.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))
  have he (i : Fin k) : M *ᵥ b i = e i • b i := hM.isHermitian.mulVec_eigenvectorBasis i
  have hLow : ∃ i, e i ≤ c := by
    by_contra hn
    have hHigh (i : Fin k) : c < e i := lt_of_not_ge fun hi => hn ⟨i, hi⟩
    apply hST
    apply Submodule.eq_of_le_of_finrank_le ?_ (by rw [hc, hSdim])
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ ((le_iSup
      (fun a : Ioi c => Module.End.eigenspace (Matrix.toLin' A) a.1) ⟨e i, hHigh i⟩)
        (Module.End.mem_eigenspace_iff.mpr (hLift (he i))))
  obtain ⟨i, hi⟩ := hLow
  have hTS : ¬topSpace A c ≤ S := fun h => hST
    (Submodule.eq_of_le_of_finrank_le h (by rw [hc, hSdim])).symm
  have hMissing : ∃ a : Ioi c, ∃ x : Fin n → ℝ,
      x ∈ Module.End.eigenspace (Matrix.toLin' A) a.1 ∧ x ∉ S := by
    by_contra hn
    apply hTS
    unfold topSpace
    exact iSup_le fun a x hx => not_not.mp (fun hxS => hn ⟨a, x, hx, hxS⟩)
  obtain ⟨a, x, hx, hxS⟩ := hMissing
  have hAx : A *ᵥ x = a.1 • x := Module.End.mem_eigenspace_iff.mp hx
  have hFx : M *ᵥ (F *ᵥ x) = a.1 • (F *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hFA, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul]
  let v := x - Fᵀ *ᵥ (F *ᵥ x)
  have hv : v ≠ 0 := by
    intro hz
    exact hxS ⟨F *ᵥ x, (sub_eq_zero.mp hz).symm⟩
  have hAv : A *ᵥ v = a.1 • v := by
    simp only [v, Matrix.mulVec_sub, hAx, hLift hFx, smul_sub]
  have hFv : F *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hFright, sub_self]
  exact ⟨b i, v, e i, a.1, hM.isHermitian.eigenvectorBasis.orthonormal.ne_zero i,
    hv, hM.eigenvalues_pos i, hi, a.2, he i, hAv, hFv⟩
private theorem exists_positive_weight_direction {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    {W : Weight k n} {M : Weight k k} (heq : IsEquilibrium τ A (W, M))
    (hwrong : (W, M) ∉ principalEquilibria τ A c) :
    ∃ (Δ : Weight k n) (η : ℝ) (Q : Weight k k), Δ ≠ 0 ∧ 0 < η ∧
      (∀ s : ℝ, rhsW A (W + s • Δ) M = s • (η • Δ)) ∧
      (∀ s : ℝ, rhsM τ A (W + s • Δ) M = (s * s) • Q) := by
  let F := filters W M
  have hM := heq.1
  have hdet := hM.det_pos.ne'.isUnit
  have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hdet
  obtain ⟨hFA, hGram⟩ := equilibrium_filter_identities hτ heq
  have hWrongSpan : Submodule.span ℝ (range fun i => F i) ≠ topSpace A c :=
    fun h => hwrong ⟨heq, hGram, h⟩
  obtain ⟨w, v, σ, ρ, hwn, hvn, hσ, hσc, hcρ, hMw, hAv, hFv⟩ :=
    exists_eigenvalue_crossing_of_nonprincipal_frame hA hc hM hFA hGram hWrongSpan
  let Δ := Matrix.vecMulVec w v
  let η := 2 * (ρ / σ - 1)
  have hη : 0 < η := by
    have hratio : 1 < ρ / σ := (lt_div_iff₀ hσ).mpr (by simpa using hσc.trans_lt hcρ)
    exact mul_pos (by norm_num) (sub_pos.mpr hratio)
  have hΔ : Δ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hwn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hvn
    intro hz
    exact mul_ne_zero hi hj (congrArg (fun X : Weight k n => X i j) hz)
  have hLeft : M * Δ = σ • Δ := by
    have hMul : M * Δ = Matrix.vecMulVec (M *ᵥ w) v := by
      ext i j
      simp only [Δ, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc]
    rw [hMul, hMw]
    ext i j
    simp only [Δ, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  have hInvΔ : M⁻¹ * Δ = σ⁻¹ • Δ := by
    have h := congrArg (fun X : Weight k n => M⁻¹ * X) hLeft
    change M⁻¹ * (M * Δ) = M⁻¹ * (σ • Δ) at h
    rw [Matrix.nonsing_inv_mul_cancel_left M Δ hdet, Matrix.mul_smul] at h
    calc
      M⁻¹ * Δ = σ⁻¹ • (σ • (M⁻¹ * Δ)) := by
        rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
      _ = σ⁻¹ • Δ := congrArg (σ⁻¹ • ·) h.symm
  have hMulRight {m : ℕ} (X : Weight n m) : Δ * X = Matrix.vecMulVec w (v ᵥ* X) := by
    ext i j
    simp only [Δ, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
      Finset.mul_sum, mul_assoc]
  have hRight : Δ * A = ρ • Δ := by
    have h : v ᵥ* A = ρ • v := by rw [← hA.eq, Matrix.vecMul_transpose, hAv]
    rw [hMulRight, h]
    ext i j
    simp only [Δ, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hLinear : M⁻¹ * Δ * A = (ρ / σ) • Δ := by
    rw [hInvΔ, Matrix.smul_mul, hRight, smul_smul, div_eq_mul_inv, mul_comm σ⁻¹ ρ]
  have hWv : W *ᵥ v = 0 := by
    rw [← hMF, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_zero]
  have hCross₁ : Δ * A * Wᵀ = 0 := by
    rw [hRight, Matrix.smul_mul, hMulRight, Matrix.vecMul_transpose, hWv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero,
      smul_zero, Matrix.zero_apply]
  have hCross₂ : W * A * Δᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.transpose_zero,
      Matrix.mul_assoc] using congrArg Matrix.transpose hCross₁
  have hCov (s : ℝ) : (W + s • Δ) * A * (W + s • Δ)ᵀ =
      W * A * Wᵀ + (s * s) • (Δ * A * Δᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hCross₁, hCross₂, smul_zero, zero_add, add_zero, smul_smul]
  have hWbase : M⁻¹ * W * A = W := hFA.trans hMF
  have hMbase : M⁻¹ * (W * A * Wᵀ) * M⁻¹ = M := by
    simpa only [Matrix.mul_assoc] using
      sub_eq_zero.mp ((smul_eq_zero.mp heq.2.2).resolve_left (inv_ne_zero hτ.ne'))
  refine ⟨Δ, η, τ⁻¹ • (M⁻¹ * (Δ * A * Δᵀ) * M⁻¹), hΔ, hη, ?_, ?_⟩
  · intro s
    rw [rhsW, filters, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      hWbase, hLinear]
    ext i j
    simp only [η, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · intro s
    rw [rhsM, Matrix.mul_assoc M⁻¹ (W + s • Δ) A,
      Matrix.mul_assoc M⁻¹ ((W + s • Δ) * A) ((W + s • Δ)ᵀ),
      hCov, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hMbase]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
theorem exists_positive_eigendirection_of_nonprincipal_equilibrium {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    {p : InitialCoordinates k n} (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c) :
    ∃ (d : InitialCoordinates k n) (η : ℝ), d ≠ 0 ∧ 0 < η ∧
      fderiv ℝ (coordinateField τ A) p d = η • d := by
  obtain ⟨Δ, η, Q, hΔ, hη, hWpath, hMpath⟩ :=
    exists_positive_weight_direction hτ hA hc heq hwrong
  let d : InitialCoordinates k n := (fun i j => Δ i j, 0)
  let q : InitialCoordinates k n := (0, fun ij => Q ij.1.1 ij.1.2)
  have hd : d ≠ 0 := by
    intro hz
    apply hΔ
    ext i j
    exact congrArg (fun x : InitialCoordinates k n => x.1 i j) hz
  have hPath (s : ℝ) : coordinateField τ A (p + s • d) = s • (η • d) + (s * s) • q := by
    have hLat : symOf (p + s • d).2 = symOf p.2 := by simp [d]
    have hFeed : Matrix.of (p + s • d).1 = Matrix.of p.1 + s • Δ := rfl
    simp only [coordinateField, hFeed, hLat, hWpath, hMpath]
    apply Prod.ext
    · funext i j
      simp [d, q, Matrix.smul_apply]
    · funext ij
      simp [d, q, Matrix.smul_apply]
  have hAlong : HasDerivAt (fun s : ℝ => coordinateField τ A (p + s • d)) (η • d) 0 := by
    have hLinear := (hasDerivAt_id (0 : ℝ)).smul_const (η • d)
    have hSquare : HasDerivAt (fun s : ℝ => s * s) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    convert hLinear.add (hSquare.smul_const q) using 1
    · funext s
      exact hPath s
    · simp
  have hLine : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hDiff := (contDiffAt_coordinateField τ A p heq.1.det_pos.ne').hasStrictFDerivAt le_rfl
  have hDiff' : HasFDerivAt (coordinateField τ A) (fderiv ℝ (coordinateField τ A) p)
      (p + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hDiff.hasFDerivAt
  have hJac : HasDerivAt (fun s : ℝ => coordinateField τ A (p + s • d))
      (fderiv ℝ (coordinateField τ A) p d) 0 := by
    exact hDiff'.comp_hasDerivAt 0 hLine
  exact ⟨d, η, hd, hη, hJac.unique hAlong⟩
end HebbianPCA
end
section
open Filter Set
open scoped Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
private theorem hasDerivAt_matrix_mul_entry {a b c : ℕ}
    {X : ℝ → Weight a b} {Y : ℝ → Weight b c} {P : Weight a b} {Q : Weight b c}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (P i j) 0)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Q i j) 0) (i : Fin a) (j : Fin c) :
    HasDerivAt (fun s => (X s * Y s) i j) ((P * Y 0 + X 0 * Q) i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (u := Finset.univ) fun l _ => (hX i l).mul (hY l j)
private theorem hasDerivAt_filters_along_line {W X : Weight k n} {M Y : Weight k k}
    (hM : M.PosDef) (i : Fin k) (j : Fin n) :
    HasDerivAt (fun s : ℝ => filters (W + s • X) (M + s • Y) i j)
      ((M⁻¹ * (X - Y * filters W M)) i j) 0 := by
  let F := filters W M
  let L (s : ℝ) := M + s • Y
  have hL0 : L 0 = M := by simp [L]
  have hCont : Continuous L := by
    refine continuous_matrix fun a b => ?_
    simpa only [L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous (fun s : ℝ => M a b + s * Y a b))
  have hDet : ∀ᶠ s in 𝓝 (0 : ℝ), (L s).det ≠ 0 :=
    hCont.matrix_det.continuousAt.eventually_ne (by simpa only [hL0] using hM.det_pos.ne')
  have hRingInverse : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  have hInv0 : ContinuousAt (fun s => (L s)⁻¹) 0 :=
    (continuousAt_matrix_inv (L 0) (by
      rw [hRingInverse, hL0]
      exact continuousAt_inv₀ hM.det_pos.ne')).comp
      hCont.continuousAt
  let P (s : ℝ) := (L s)⁻¹ * (X - Y * F)
  have hP : ContinuousAt (fun s => P s i j) 0 := by
    have hc : Continuous (fun N : Weight k k => (N * (X - Y * F)) i j) :=
      ((continuous_apply j).comp (continuous_apply i)).comp
        (continuous_id.matrix_mul continuous_const)
    exact hc.continuousAt.comp hInv0
  have hFactor : ∀ᶠ s : ℝ in 𝓝 0, filters (W + s • X) (L s) = F + s • P s := by
    filter_upwards [hDet] with s hs
    have hMF : M * F = W := Matrix.mul_nonsing_inv_cancel_left M W hM.det_pos.ne'.isUnit
    have hSplit : W + s • X = L s * F + s • (X - Y * F) := by
      simp only [L, Matrix.add_mul, Matrix.smul_mul, hMF, smul_sub]
      abel
    rw [filters, hSplit, Matrix.mul_add, Matrix.mul_smul,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hs)]
  have hRate : HasDerivAt (fun s : ℝ => F i j + s * P s i j) (P 0 i j) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine hP.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    simp only [zero_add, zero_mul, add_zero, add_sub_cancel_left, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hEq : (fun s : ℝ => filters (W + s • X) (L s) i j) =ᶠ[𝓝 0]
      (fun s : ℝ => F i j + s * P s i j) := by
    filter_upwards [hFactor] with s hs
    rw [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [P, hL0] using hRate.congr_of_eventuallyEq hEq
theorem coordinateField_jacobian_apply (τ : ℝ) (A : Weight n n) (p d : InitialCoordinates k n)
    (hp : (symOf p.2).PosDef) :
    let M := symOf p.2
    let F := filters (Matrix.of p.1) M
    let X := Matrix.of d.1
    let Y := symOf d.2
    let D := M⁻¹ * (X - Y * F)
    fderiv ℝ (coordinateField τ A) p d =
      (fun i j => ((2 : ℝ) • (D * A - X)) i j,
        fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) := by
  let W := Matrix.of p.1
  let M := symOf p.2
  let X := Matrix.of d.1
  let Y := symOf d.2
  let F := filters W M
  let D := M⁻¹ * (X - Y * F)
  let l := fun s : ℝ => p + s • d
  let Ws := fun s : ℝ => W + s • X
  let Ms := fun s : ℝ => M + s • Y
  let Fs := fun s : ℝ => filters (Ws s) (Ms s)
  have hW (s : ℝ) : Matrix.of (l s).1 = Ws s := rfl
  have hM (s : ℝ) : symOf (l s).2 = Ms s := by
    ext i j
    by_cases h : i ≤ j <;> simp [l, Ms, M, Y, symOf, h]
  have hF0 : Fs 0 = F := by simp [Fs, Ws, Ms, F]
  have hCov (s : ℝ) : (Ms s)⁻¹ * Ws s * A * (Ws s)ᵀ * (Ms s)⁻¹ =
      Fs s * A * (Fs s)ᵀ := by
    have hSym : (Ms s)ᵀ = Ms s := by rw [← hM]; exact (symOf_isSymm (l s).2).eq
    have hInv : ((Ms s)⁻¹)ᵀ = (Ms s)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSym]
    simp only [Fs, filters, Matrix.transpose_mul, hInv, Matrix.mul_assoc]
  have hFs (i : Fin k) (j : Fin n) : HasDerivAt (fun s => Fs s i j) (D i j) 0 :=
    hasDerivAt_filters_along_line hp i j
  have hAconst (i j : Fin n) : HasDerivAt (fun _ : ℝ => A i j) ((0 : Weight n n) i j) 0 :=
    hasDerivAt_const _ _
  have hFA (i : Fin k) (j : Fin n) : HasDerivAt (fun s => (Fs s * A) i j) ((D * A) i j) 0 := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul_entry hFs hAconst i j
  have hFF (i j : Fin k) : HasDerivAt (fun s => (Fs s * A * (Fs s)ᵀ) i j)
      ((D * A * Fᵀ + F * A * Dᵀ) i j) 0 := by
    simpa only [hF0] using hasDerivAt_matrix_mul_entry hFA (fun a b => hFs b a) i j
  have hPath : HasDerivAt (fun s : ℝ => coordinateField τ A (l s))
      (fun i j => ((2 : ℝ) • (D * A - X)) i j,
        fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) 0 := by
    have hFeed : HasDerivAt (fun s : ℝ => (coordinateField τ A (l s)).1)
        (fun i j => ((2 : ℝ) • (D * A - X)) i j) 0 := by
      refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
      have hx : HasDerivAt (fun s : ℝ => W i j + s * X i j) (X i j) 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) (X i j)).const_add (W i j)
      simpa only [coordinateField, hW, hM, rhsW, Ws, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul] using ((hFA i j).sub hx).const_mul 2
    have hLat : HasDerivAt (fun s : ℝ => (coordinateField τ A (l s)).2)
        (fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) 0 := by
      refine hasDerivAt_pi.mpr fun ij => ?_
      let i := ij.1.1
      let j := ij.1.2
      have hy : HasDerivAt (fun s : ℝ => M i j + s * Y i j) (Y i j) 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) (Y i j)).const_add (M i j)
      simpa only [coordinateField, hW, hM, rhsM, hCov, Ms, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, i, j] using ((hFF i j).sub hy).const_mul τ⁻¹
    exact hFeed.prodMk hLat
  have hl : HasDerivAt l d 0 := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hSmooth : HasFDerivAt (coordinateField τ A) (fderiv ℝ (coordinateField τ A) p) (l 0) := by
    simpa only [l, zero_smul, add_zero] using
      ((contDiffAt_coordinateField τ A p hp.det_pos.ne').hasStrictFDerivAt le_rfl).hasFDerivAt
  exact (hSmooth.comp_hasDerivAt 0 hl).unique hPath
theorem coordinateField_jacobian_invariant_blocks {τ : ℝ} (hτ : 0 < τ)
    {A : Weight n n} (hA : A.IsSymm) (p d : InitialCoordinates k n)
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2)) :
    let M := symOf p.2
    let F := filters (Matrix.of p.1) M
    let X := Matrix.of d.1
    let Y := symOf d.2
    let U := X * Fᵀ
    let V := X - U * F
    let L := M⁻¹ * (U - Y) * M
    let rate := fderiv ℝ (coordinateField τ A) p d
    let dW := Matrix.of rate.1
    let dM := symOf rate.2
    V * Fᵀ = 0 ∧
      dW * Fᵀ = (2 : ℝ) • (L - U) ∧
      dW - (dW * Fᵀ) * F = (2 : ℝ) • (M⁻¹ * V * A - V) ∧
      dM = τ⁻¹ • (L + Lᵀ - Y) := by
  let M := symOf p.2
  let F := filters (Matrix.of p.1) M
  let X := Matrix.of d.1
  let Y := symOf d.2
  let U := X * Fᵀ
  let V := X - U * F
  let L := M⁻¹ * (U - Y) * M
  let D := M⁻¹ * (X - Y * F)
  let rate := fderiv ℝ (coordinateField τ A) p d
  let dW := Matrix.of rate.1
  let dM := symOf rate.2
  have hp := heq.1
  obtain ⟨hFA, hGram⟩ := equilibrium_filter_identities hτ heq
  change F * A = M * F at hFA
  change F * Fᵀ = 1 at hGram
  have hMs : Mᵀ = M := (symOf_isSymm p.2).eq
  have hAF : A * Fᵀ = Fᵀ * M := by
    simpa only [Matrix.transpose_mul, hA.eq, hMs] using congrArg Matrix.transpose hFA
  have hProj : D * A * Fᵀ = L := by
    have hDF : D * Fᵀ = M⁻¹ * (U - Y) := by
      simp only [D, U, Matrix.mul_assoc M⁻¹ _ Fᵀ, Matrix.sub_mul, Matrix.mul_assoc Y F Fᵀ,
        hGram, Matrix.mul_one]
    rw [Matrix.mul_assoc D A Fᵀ, hAF, ← Matrix.mul_assoc D Fᵀ M, hDF]
  have hProjT : F * A * Dᵀ = Lᵀ := by
    rw [← hProj]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hW : dW = (2 : ℝ) • (D * A - X) := by
    change Matrix.of rate.1 = _
    rw [show rate = _ from coordinateField_jacobian_apply τ A p d hp]
    rfl
  have hSym : (τ⁻¹ • (L + Lᵀ - Y)).IsSymm := by
    change (τ⁻¹ • (L + Lᵀ - Y))ᵀ = _
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_transpose, show Yᵀ = Y from (symOf_isSymm d.2).eq, add_comm Lᵀ L]
  have hMrate : dM = τ⁻¹ • (L + Lᵀ - Y) := by
    change symOf rate.2 = _
    rw [show rate = _ from coordinateField_jacobian_apply τ A p d hp]
    change symOf (fun ij => (τ⁻¹ • (D * A * Fᵀ + F * A * Dᵀ - Y)) ij.1.1 ij.1.2) = _
    rw [hProj, hProjT, symOf_restrict_upper hSym]
  have hSelected : dW * Fᵀ = (2 : ℝ) • (L - U) := by
    rw [hW, Matrix.smul_mul, Matrix.sub_mul, hProj]
  have hV : V * Fᵀ = 0 := by
    rw [show V = X - U * F from rfl, Matrix.sub_mul, Matrix.mul_assoc U F Fᵀ, hGram,
      Matrix.mul_one, sub_self]
  have hComplement : dW - (dW * Fᵀ) * F = (2 : ℝ) • (M⁻¹ * V * A - V) := by
    have hLF : L * F = M⁻¹ * ((U - Y) * F) * A := by
      simp only [L, Matrix.mul_assoc, ← hFA]
    have hDA : D * A - L * F = M⁻¹ * V * A := by
      rw [hLF, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      simp only [D, V, Matrix.sub_mul]
      abel
    rw [hSelected, hW, Matrix.smul_mul, ← smul_sub, Matrix.sub_mul, ← hDA]
    congr 1
    dsimp only [V]
    abel
  exact ⟨hV, hSelected, hComplement, hMrate⟩
noncomputable def diagonalSelectedBlock (τ : ℝ) : Weight 2 2 :=
  !![0, -2; 2 / τ, -3 / τ]
noncomputable def offDiagonalSelectedBlock (τ r : ℝ) : Weight 3 3 :=
  !![2 * (r - 1), 0, -2 * r;
    0, 2 * (r⁻¹ - 1), -2 * r⁻¹;
    r / τ, r⁻¹ / τ, -(r + r⁻¹ + 1) / τ]
private theorem inverse_diagonal_of_pos (σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i) :
    (Matrix.diagonal σ)⁻¹ = Matrix.diagonal (fun i => (σ i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_mul, (hσ i).ne']
  · simp [Matrix.diagonal_mul, Matrix.one_apply, hij]
theorem selectedBlock_rates_in_diagonal_basis (τ : ℝ) (σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i)
    (X Y : Weight k k) (hY : Y.IsSymm) :
    let M := Matrix.diagonal σ
    let L := M⁻¹ * (X - Y) * M
    let dX := (2 : ℝ) • (L - X)
    let dY := τ⁻¹ • (L + Lᵀ - Y)
    (∀ i, ![dX i i, dY i i] = diagonalSelectedBlock τ *ᵥ ![X i i, Y i i]) ∧
      (∀ i j, i < j → ![dX i j, dX j i, dY i j] =
        offDiagonalSelectedBlock τ (σ j / σ i) *ᵥ ![X i j, X j i, Y i j]) := by
  let M := Matrix.diagonal σ
  let L := M⁻¹ * (X - Y) * M
  let dX := (2 : ℝ) • (L - X)
  let dY := τ⁻¹ • (L + Lᵀ - Y)
  have hL (i j : Fin k) : L i j = (σ j / σ i) * (X i j - Y i j) := by
    simp only [L, M, inverse_diagonal_of_pos σ hσ, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.sub_apply, div_eq_mul_inv]
    ring
  have hDiag (i : Fin k) : L i i = X i i - Y i i := by
    rw [hL, div_self (hσ i).ne', one_mul]
  change (∀ i, _ = _) ∧ (∀ i j, i < j → _)
  constructor
  · intro i
    change ![dX i i, dY i i] = _
    funext a
    simp only [dX, dY, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, hDiag]
    fin_cases a <;> simp [diagonalSelectedBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      div_eq_mul_inv]
    all_goals ring
  · intro i j _
    change ![dX i j, dX j i, dY i j] = _
    funext a
    simp only [dX, dY, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, hL, hY.apply i j]
    fin_cases a <;>
      simp [offDiagonalSelectedBlock, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, inv_div, div_eq_mul_inv] <;> ring
private theorem orthogonal_conjugate_mul (Q X Y : Weight k k) (hQ : Q * Qᵀ = 1) :
    Qᵀ * (X * Y) * Q = (Qᵀ * X * Q) * (Qᵀ * Y * Q) := by
  calc
    _ = Qᵀ * (X * (Q * Qᵀ) * Y) * Q := by rw [hQ, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]
private theorem orthogonal_conjugate_inverse {Q M : Weight k k}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hM : M.PosDef) :
    (Qᵀ * M * Q)⁻¹ = Qᵀ * M⁻¹ * Q := by
  apply Matrix.inv_eq_right_inv
  rw [← orthogonal_conjugate_mul _ _ _ hRight, Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit,
    Matrix.mul_one, hLeft]
theorem selectedBlock_rates_under_orthogonal_change (τ : ℝ) {Q M : Weight k k}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hM : M.PosDef)
    {σ : Fin k → ℝ} (hDiag : Qᵀ * M * Q = Matrix.diagonal σ) (X Y : Weight k k) :
    let L := M⁻¹ * (X - Y) * M
    let X' := Qᵀ * X * Q
    let Y' := Qᵀ * Y * Q
    let D := Matrix.diagonal σ
    let L' := D⁻¹ * (X' - Y') * D
    Qᵀ * ((2 : ℝ) • (L - X)) * Q = (2 : ℝ) • (L' - X') ∧
      Qᵀ * (τ⁻¹ • (L + Lᵀ - Y)) * Q = τ⁻¹ • (L' + (L')ᵀ - Y') := by
  let C (P : Weight k k) := Qᵀ * P * Q
  let L := M⁻¹ * (X - Y) * M
  let D := Matrix.diagonal σ
  let L' := D⁻¹ * (C X - C Y) * D
  have hMul (P R : Weight k k) : C (P * R) = C P * C R :=
    orthogonal_conjugate_mul _ _ _ hRight
  have hSub (P R : Weight k k) : C (P - R) = C P - C R := by
    simp only [C, Matrix.mul_sub, Matrix.sub_mul]
  have hAdd (P R : Weight k k) : C (P + R) = C P + C R := by
    simp only [C, Matrix.mul_add, Matrix.add_mul]
  have hSmul (a : ℝ) (P : Weight k k) : C (a • P) = a • C P := by
    simp only [C, Matrix.mul_smul, Matrix.smul_mul]
  have hTranspose (P : Weight k k) : C Pᵀ = (C P)ᵀ := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD : C M = D := hDiag
  have hInverse : C M⁻¹ = D⁻¹ := by
    rw [← hD]
    exact (orthogonal_conjugate_inverse hLeft hRight hM).symm
  have hL : C L = L' := by simp only [L, L', hMul, hSub, hD, hInverse]
  change C ((2 : ℝ) • (L - X)) = (2 : ℝ) • (L' - C X) ∧
    C (τ⁻¹ • (L + Lᵀ - Y)) = τ⁻¹ • (L' + (L')ᵀ - C Y)
  simp only [hSmul, hSub, hAdd, hTranspose, hL, and_self]
theorem complementaryBlock_rates_under_orthogonal_changes {Q M : Weight k k} {P A : Weight n n}
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) (hInput : P * Pᵀ = 1) (hM : M.PosDef)
    {σ : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) {ρ : Fin n → ℝ}
    (hDiagM : Qᵀ * M * Q = Matrix.diagonal σ) (hDiagA : Pᵀ * A * P = Matrix.diagonal ρ)
    (V : Weight k n) (i : Fin k) (j : Fin n) :
    (Qᵀ * ((2 : ℝ) • (M⁻¹ * V * A - V)) * P) i j =
      (2 * (ρ j / σ i - 1)) * (Qᵀ * V * P) i j := by
  have hInverse : Qᵀ * M⁻¹ * Q = (Matrix.diagonal σ)⁻¹ := by
    rw [← hDiagM]
    exact (orthogonal_conjugate_inverse hLeft hRight hM).symm
  have hProd : Qᵀ * (M⁻¹ * V * A) * P =
      (Qᵀ * M⁻¹ * Q) * (Qᵀ * V * P) * (Pᵀ * A * P) := by
    calc
      _ = Qᵀ * (M⁻¹ * (Q * Qᵀ) * V * (P * Pᵀ) * A) * P := by
        rw [hRight, hInput, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hProd,
    hInverse, hDiagA, inverse_diagonal_of_pos σ hσ]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, div_eq_mul_inv]
  ring
private theorem quadratic_factors_of_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hdisc : 0 < b ^ 2 - 4 * c) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧
      ∀ z : ℝ, z ^ 2 + b * z + c = (z - lo) * (z - hi) := by
  let d := Real.sqrt (b ^ 2 - 4 * c)
  have hd : 0 < d := Real.sqrt_pos.2 hdisc
  have hd2 : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc.le
  have hlt : d < b := lt_of_mul_self_lt_mul_self₀ hb.le (by nlinarith only [hd2, hc])
  refine ⟨(-b - d) / 2, (-b + d) / 2, by linarith, by linarith, fun z => ?_⟩
  nlinarith only [hd2]
theorem diagonalSelectedBlock_det_factors {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧
      ∀ z : ℝ, (z • (1 : Weight 2 2) - diagonalSelectedBlock τ).det = (z - lo) * (z - hi) := by
  have hdisc : 0 < (3 / τ) ^ 2 - 4 * (4 / τ) := by
    have h : (3 / τ) ^ 2 - 4 * (4 / τ) = (9 - 16 * τ) / τ ^ 2 := by
      field_simp [hτ.ne']
      ring
    rw [h]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨lo, hi, hlo, hhi, hFactor⟩ := quadratic_factors_of_pos
    (div_pos (by norm_num) hτ) (div_pos (by norm_num) hτ) hdisc
  refine ⟨lo, hi, hlo, hhi, fun z => ?_⟩
  rw [← hFactor]
  simp [diagonalSelectedBlock, Matrix.det_fin_two, Matrix.one_apply, div_eq_mul_inv]
  ring
theorem offDiagonalSelectedBlock_det_factors {τ r : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hr : 0 < r) : ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧ ∀ z : ℝ,
      (z • (1 : Weight 3 3) - offDiagonalSelectedBlock τ r).det = z * ((z - lo) * (z - hi)) := by
  let ε := 1 - 2 * τ
  let s := r + r⁻¹
  let u := ε * s + 4 * τ
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hs : 0 < s := add_pos hr (inv_pos.mpr hr)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (mul_nonneg hε hs.le) (by positivity)
  have hdisc : 0 < ((u + 1) / τ) ^ 2 - 4 * (2 * u / τ) := by
    have h : ((u + 1) / τ) ^ 2 - 4 * (2 * u / τ) =
        ((ε * s + 1) ^ 2 + 8 * τ * ε) / τ ^ 2 := by
      dsimp only [u, ε]
      field_simp [hτ.ne']
      ring
    rw [h]
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by positivity)) (by positivity))
      (by positivity)
  obtain ⟨lo, hi, hlo, hhi, hFactor⟩ := quadratic_factors_of_pos
    (div_pos (by positivity : 0 < u + 1) hτ) (div_pos (by positivity : 0 < 2 * u) hτ) hdisc
  refine ⟨lo, hi, hlo, hhi, fun z => ?_⟩
  rw [← hFactor]
  simp [offDiagonalSelectedBlock, Matrix.det_fin_three, Matrix.one_apply, u, ε, s]
  field_simp [hτ.ne', hr.ne']
  ring
private theorem eigenbasis_of_distinct_determinant_roots {d : ℕ} [Nonempty (Fin d)]
    (B : Weight d d) (e : Fin d → ℝ) (he : Function.Injective e)
    (hdet : ∀ i, (e i • (1 : Weight d d) - B).det = 0) :
    ∃ b : Basis (Fin d) ℝ (Fin d → ℝ), ∀ i, B *ᵥ b i = e i • b i := by
  classical
  have hEigens (i : Fin d) : ∃ v : Fin d → ℝ,
      Module.End.HasEigenvector (Matrix.toLin' B) (e i) v := by
    let L := Matrix.toLin' (e i • (1 : Weight d d) - B)
    have h0 : LinearMap.det L = 0 := by
      dsimp only [L]
      rw [LinearMap.det_toLin', hdet]
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hzero : (e i • (1 : Weight d d) - B) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hzero
    exact ⟨v, Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hzero).symm, hvne⟩
  choose v hv using hEigens
  have hLI := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' B) e he v hv
  have hc : Fintype.card (Fin d) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Fintype.card_fin, Module.finrank_fin_fun]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hLI hc, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (hv i).apply_eq_smul
theorem diagonalSelectedBlock_has_eigenbasis {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) :
    ∃ (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)) (e : Fin 2 → ℝ),
      (∀ i, e i < 0) ∧ ∀ i, diagonalSelectedBlock τ *ᵥ b i = e i • b i := by
  obtain ⟨lo, hi, hlo, hhi, hdet⟩ := diagonalSelectedBlock_det_factors hτ hhalf
  let e : Fin 2 → ℝ := ![lo, hi]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [e, hlo.ne, hlo.ne'] at h ⊢
  have hroots (i : Fin 2) : (e i • (1 : Weight 2 2) - diagonalSelectedBlock τ).det = 0 := by
    rw [hdet]
    fin_cases i <;> simp [e]
  obtain ⟨b, hb⟩ := eigenbasis_of_distinct_determinant_roots _ e he hroots
  refine ⟨b, e, fun i => ?_, hb⟩
  fin_cases i <;> simp [e, hlo.trans hhi, hhi]
theorem offDiagonalSelectedBlock_has_eigenbasis {τ r : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hr : 0 < r) : ∃ (b : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (e : Fin 3 → ℝ),
      e 0 < 0 ∧ e 1 < 0 ∧ e 2 = 0 ∧ ∀ i, offDiagonalSelectedBlock τ r *ᵥ b i = e i • b i := by
  obtain ⟨lo, hi, hlo, hhi, hdet⟩ := offDiagonalSelectedBlock_det_factors hτ hhalf hr
  have hlo0 := hlo.trans hhi
  let e : Fin 3 → ℝ := ![lo, hi, 0]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [e, hlo.ne, hlo.ne', hlo0.ne, hlo0.ne',
      hhi.ne, hhi.ne'] at h ⊢
  have hroots (i : Fin 3) : (e i • (1 : Weight 3 3) - offDiagonalSelectedBlock τ r).det = 0 := by
    rw [hdet]
    fin_cases i <;> simp [e]
  obtain ⟨b, hb⟩ := eigenbasis_of_distinct_determinant_roots _ e he hroots
  exact ⟨b, e, hlo0, hhi, rfl, hb⟩
end HebbianPCA
end
section
open Filter Set
open scoped Matrix Topology
namespace HebbianPCA
section DiagonalCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem diagonal_coordinates_of_separating_eigenfunctionals {I : Type*} (D : E →L[ℝ] E)
    (l : I → E →ₗ[ℝ] ℝ) (a : I → ℝ) (hl : ∀ i v, l i (D v) = a i * l i v)
    (hsep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ m : ℕ, ∃ e : E ≃L[ℝ] (Fin m → ℝ), ∃ r : Fin m → ℝ,
      ∀ v i, e (D v) i = r i * e v i := by
  classical
  let S : Set (E →ₗ[ℝ] ℝ) := range l
  have hS : Submodule.span ℝ S = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! hn
    exact hv (hsep v fun i => hn (l i) ⟨i, rfl⟩)
  let hEmpty : LinearIndepOn ℝ id (∅ : Set (E →ₗ[ℝ] ℝ)) := linearIndepOn_empty ℝ id
  let hSub : (∅ : Set (E →ₗ[ℝ] ℝ)) ⊆ S := empty_subset S
  let hTop : ⊤ ≤ Submodule.span ℝ S := hS.ge
  let B := Basis.extendLe hEmpty hSub hTop
  let t := hEmpty.extend hSub
  letI : Fintype t := FiniteDimensional.fintypeBasisIndex B
  let m := Fintype.card t
  let ι : t ≃ Fin m := Fintype.equivFin t
  let b := B.reindex ι
  have hBasis (i : Fin m) : ∃ j, l j = b i := by
    have hMem : B (ι.symm i) ∈ S := Basis.extendLe_subset hEmpty hSub hTop ⟨_, rfl⟩
    simpa only [Basis.reindex_apply, b] using hMem
  choose j hj using hBasis
  let e := ((Module.evalEquiv ℝ E).trans b.dualBasis.equivFun).toContinuousLinearEquiv
  refine ⟨m, e, fun i => a (j i), fun v i => ?_⟩
  change b.dualBasis.equivFun (Module.evalEquiv ℝ E (D v)) i =
    a (j i) * b.dualBasis.equivFun (Module.evalEquiv ℝ E v) i
  simpa only [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply, ← hj i]
    using hl (j i) v
theorem cone_of_real_diagonal_coordinates (D : E →L[ℝ] E) {m : ℕ}
    (e : E ≃L[ℝ] (Fin m → ℝ)) (r : Fin m → ℝ) (he : ∀ v i, e (D v) i = r i * e v i)
    (hr : ∃ i, 0 < r i) {T : ℝ} (hT : 0 < T) :
    ∃ (u : E ≃L[ℝ] (({i // r i ≤ 0} → ℝ) × ({i // ¬r i ≤ 0} → ℝ))) (b : ℝ),
      1 < b ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
        let w := u (NormedSpace.exp ℝ (T • D) (u.symm v))
        ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖ := by
  classical
  let I := {i // r i ≤ 0}
  let J := {i // ¬r i ≤ 0}
  let split : (Fin m → ℝ) ≃ₗ[ℝ] ((I → ℝ) × (J → ℝ)) :=
    { Equiv.piEquivPiSubtypeProd (fun i => r i ≤ 0) (fun _ => ℝ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let u := (e.toLinearEquiv.trans split).toContinuousLinearEquiv
  letI : Nonempty J := by obtain ⟨i, hi⟩ := hr; exact ⟨⟨i, not_le_of_gt hi⟩⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : J => r i)
    Finset.univ_nonempty
  let b := Real.exp (T * r j)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (mul_pos hT (lt_of_not_ge j.2))
  have hExp (v : E) (i : Fin m) : e (NormedSpace.exp ℝ (T • D) v) i =
      Real.exp (T * r i) * e v i := by
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
      e.toContinuousLinearMap
    exact eigenfunctional_exp_apply D L (r i) (fun x => he x i) v T
  refine ⟨u, b, hb, fun v hv => ?_⟩
  let w := u (NormedSpace.exp ℝ (T • D) (u.symm v))
  have hI (i : I) : w.1 i = Real.exp (T * r i) * v.1 i := by
    have h : e (u.symm v) i = v.1 i := by
      change (u (u.symm v)).1 i = v.1 i
      rw [u.apply_symm_apply]
    change e (NormedSpace.exp ℝ (T • D) (u.symm v)) i = _
    rw [hExp, h]
  have hJ (i : J) : w.2 i = Real.exp (T * r i) * v.2 i := by
    have h : e (u.symm v) i = v.2 i := by
      change (u (u.symm v)).2 i = v.2 i
      rw [u.apply_symm_apply]
    change e (NormedSpace.exp ℝ (T • D) (u.symm v)) i = _
    rw [hExp, h]
  change ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [hI, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hT.le i.2))).trans (norm_le_pi_norm v.1 i)).trans hv
  · rw [← norm_smul_of_nonneg (zero_le_one.trans hb.le) v.2]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    apply le_trans _ (norm_le_pi_norm w.2 i)
    rw [hJ]
    change ‖b * v.2 i‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hmin _ (Finset.mem_univ _)) hT.le)) (norm_nonneg _)
end DiagonalCone
variable {k n : ℕ}
private def matrixSandwich {a b c d : ℕ} (X : Weight a b) (Y : Weight c d) :
    Weight b c →ₗ[ℝ] Weight a d where
  toFun Z := X * Z * Y
  map_add' U V := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t U := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
private def weightProjection (k n : ℕ) : InitialCoordinates k n →ₗ[ℝ] Weight k n where
  toFun x := Matrix.of x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def lateralProjection (k n : ℕ) : InitialCoordinates k n →ₗ[ℝ] Weight k k where
  toFun x := symOf x.2
  map_add' x y := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
  map_smul' t x := by
    ext i j
    by_cases h : i ≤ j <;> simp [symOf, h]
private def matrixEntryMap {a b : ℕ} (i : Fin a) (j : Fin b) : Weight a b →ₗ[ℝ] ℝ where
  toFun Z := Z i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem orthogonal_diagonalizing_frame {m : ℕ} {B : Weight m m} (hB : B.IsHermitian) :
    ∃ Q : Weight m m, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * B * Q = Matrix.diagonal hB.eigenvalues := by
  let Q : Weight m m := hB.eigenvectorUnitary
  have hLeft : Qᵀ * Q = 1 := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hRight : Q * Qᵀ = 1 := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hSpec : B = Q * Matrix.diagonal hB.eigenvalues * Qᵀ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  refine ⟨Q, hLeft, hRight, ?_⟩
  calc
    _ = Qᵀ * (Q * Matrix.diagonal hB.eigenvalues * Qᵀ) * Q := by rw [← hSpec]
    _ = (Qᵀ * Q) * Matrix.diagonal hB.eigenvalues * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hLeft, Matrix.one_mul, Matrix.mul_one]
private theorem eigenbasis_coord_mulVec {m : ℕ} (B : Weight m m)
    (b : Basis (Fin m) ℝ (Fin m → ℝ)) (e : Fin m → ℝ)
    (he : ∀ i, B *ᵥ b i = e i • b i) (v : Fin m → ℝ) (i : Fin m) :
    b.coord i (B *ᵥ v) = e i * b.coord i v := by
  have h : (b.coord i).comp (Matrix.toLin' B) = e i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, he, map_smul, LinearMap.smul_apply]
    by_cases hij : j = i
    · rw [hij]
    · simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hij]
  exact DFunLike.congr_fun h v
private theorem matrix_eq_zero_of_orthogonal_sandwich {Q : Weight k k} {P : Weight n n}
    (hQ : Q * Qᵀ = 1) (hP : P * Pᵀ = 1) {Z : Weight k n}
    (hZ : Qᵀ * Z * P = 0) : Z = 0 := by
  calc
    Z = (Q * Qᵀ) * Z * (P * Pᵀ) := by rw [hQ, hP, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * Z * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
theorem interior_jacobian_has_real_diagonal_coordinates {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.IsSymm) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2)) :
    ∃ m : ℕ, ∃ e : InitialCoordinates k n ≃L[ℝ] (Fin m → ℝ), ∃ r : Fin m → ℝ,
      ∀ v i, e (fderiv ℝ (coordinateField τ A) p v) i = r i * e v i := by
  classical
  let E := InitialCoordinates k n
  let J := fderiv ℝ (coordinateField τ A) p
  let M := symOf p.2
  let F := filters (Matrix.of p.1) M
  have hM : M.PosDef := heq.1
  have hAh : A.IsHermitian := by simpa using hA.eq
  let σ := hM.isHermitian.eigenvalues
  let ρ := hAh.eigenvalues
  have hσ (i : Fin k) : 0 < σ i := hM.eigenvalues_pos i
  obtain ⟨Q, hQl, hQr, hDiagM⟩ := orthogonal_diagonalizing_frame hM.isHermitian
  obtain ⟨P, _, hPr, hDiagA⟩ := orthogonal_diagonalizing_frame hAh
  let U : E →ₗ[ℝ] Weight k k := (matrixSandwich 1 Fᵀ).comp (weightProjection k n)
  let Y : E →ₗ[ℝ] Weight k k := lateralProjection k n
  let V : E →ₗ[ℝ] Weight k n := weightProjection k n - (matrixSandwich 1 F).comp U
  let Uc := (matrixSandwich Qᵀ Q).comp U
  let Yc := (matrixSandwich Qᵀ Q).comp Y
  let Vc := (matrixSandwich Qᵀ P).comp V
  have hUview (v : E) : U v = Matrix.of v.1 * Fᵀ := by
    simp only [U, LinearMap.comp_apply, matrixSandwich, weightProjection, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.one_mul]
  have hYview (v : E) : Y v = symOf v.2 := rfl
  have hVview (v : E) : V v = Matrix.of v.1 - U v * F := by
    simp only [V, LinearMap.sub_apply, LinearMap.comp_apply, matrixSandwich, weightProjection,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul]
  have hRates (v : E) :
      let L := M⁻¹ * (U v - Y v) * M
      U (J v) = (2 : ℝ) • (L - U v) ∧
      V (J v) = (2 : ℝ) • (M⁻¹ * V v * A - V v) ∧ Y (J v) = τ⁻¹ • (L + Lᵀ - Y v) := by
    simpa only [J, hUview, hYview, hVview, M, F] using
      (coordinateField_jacobian_invariant_blocks hτ hA p v heq).2
  have hRatesC (v : E) :
      let D := Matrix.diagonal σ
      let L := D⁻¹ * (Uc v - Yc v) * D
      Uc (J v) = (2 : ℝ) • (L - Uc v) ∧ Yc (J v) = τ⁻¹ • (L + Lᵀ - Yc v) := by
    have h := hRates v
    change (Qᵀ * U (J v) * Q = _) ∧ (Qᵀ * Y (J v) * Q = _)
    rw [h.1, h.2.2]
    exact selectedBlock_rates_under_orthogonal_change τ hQl hQr hM hDiagM (U v) (Y v)
  have hExt (v : E) (i : Fin k) (j : Fin n) : Vc (J v) i j =
      (2 * (ρ j / σ i - 1)) * Vc v i j := by
    change (Qᵀ * V (J v) * P) i j = _
    rw [(hRates v).2.1]
    exact complementaryBlock_rates_under_orthogonal_changes hQl hQr hPr hM hσ hDiagM hDiagA
      (V v) i j
  have hSym (v : E) : (Yc v).IsSymm := by
    change (Qᵀ * Y v * Q)ᵀ = Qᵀ * Y v * Q
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      show (Y v)ᵀ = Y v from (symOf_isSymm v.2).eq]
  let Pairs := {ij : Fin k × Fin k // ij.1 < ij.2}
  let B2 (i : Fin k) : E →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi
    ![(matrixEntryMap i i).comp Uc, (matrixEntryMap i i).comp Yc]
  let B3 (ij : Pairs) : E →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi
    ![(matrixEntryMap ij.1.1 ij.1.2).comp Uc, (matrixEntryMap ij.1.2 ij.1.1).comp Uc,
      (matrixEntryMap ij.1.1 ij.1.2).comp Yc]
  have hB2 (i : Fin k) (v : E) : B2 i v = ![Uc v i i, Yc v i i] := by
    funext a
    fin_cases a <;> rfl
  have hB3 (ij : Pairs) (v : E) : B3 ij v =
      ![Uc v ij.1.1 ij.1.2, Uc v ij.1.2 ij.1.1, Yc v ij.1.1 ij.1.2] := by
    funext a
    fin_cases a <;> rfl
  have hB2rate (v : E) (i : Fin k) : B2 i (J v) = diagonalSelectedBlock τ *ᵥ B2 i v := by
    rw [hB2 i (J v), hB2 i v, (hRatesC v).1, (hRatesC v).2]
    exact (selectedBlock_rates_in_diagonal_basis τ σ hσ (Uc v) (Yc v) (hSym v)).1 i
  have hB3rate (v : E) (ij : Pairs) : B3 ij (J v) =
      offDiagonalSelectedBlock τ (σ ij.1.2 / σ ij.1.1) *ᵥ B3 ij v := by
    rw [hB3 ij (J v), hB3 ij v, (hRatesC v).1, (hRatesC v).2]
    exact (selectedBlock_rates_in_diagonal_basis τ σ hσ (Uc v) (Yc v) (hSym v)).2 _ _ ij.2
  obtain ⟨b₂, e₂, _, hEig₂⟩ := diagonalSelectedBlock_has_eigenbasis hτ hhalf
  choose b₃ e₃ _ _ _ hEig₃ using fun ij : Pairs =>
    offDiagonalSelectedBlock_has_eigenbasis hτ hhalf (div_pos (hσ ij.1.2) (hσ ij.1.1))
  let Index := (Fin k × Fin n) ⊕ ((Fin k × Fin 2) ⊕ (Pairs × Fin 3))
  let l : Index → E →ₗ[ℝ] ℝ
    | .inl (i,j) => (matrixEntryMap i j).comp Vc
    | .inr (.inl (i,j)) => (b₂.coord j).comp (B2 i)
    | .inr (.inr (ij,j)) => ((b₃ ij).coord j).comp (B3 ij)
  let r : Index → ℝ
    | .inl (i,j) => 2 * (ρ j / σ i - 1)
    | .inr (.inl (_,j)) => e₂ j
    | .inr (.inr (ij,j)) => e₃ ij j
  apply diagonal_coordinates_of_separating_eigenfunctionals J l r
  · rintro (⟨i,j⟩ | (⟨i,j⟩ | ⟨ij,j⟩)) v
    · exact hExt v i j
    · change b₂.coord j (B2 i (J v)) = e₂ j * b₂.coord j (B2 i v)
      rw [hB2rate]
      exact eigenbasis_coord_mulVec _ b₂ e₂ hEig₂ _ _
    · change (b₃ ij).coord j (B3 ij (J v)) = e₃ ij j * (b₃ ij).coord j (B3 ij v)
      rw [hB3rate]
      exact eigenbasis_coord_mulVec _ (b₃ ij) (e₃ ij) (hEig₃ ij) _ _
  · intro v hv
    have hVzero : Vc v = 0 := by
      ext i j
      exact hv (.inl (i,j))
    have hB2zero (i : Fin k) : B2 i v = 0 := by
      apply b₂.equivFun.injective
      funext j
      simpa [Basis.equivFun_apply, Basis.coord_apply] using hv (.inr (.inl (i,j)))
    have hB3zero (ij : Pairs) : B3 ij v = 0 := by
      apply (b₃ ij).equivFun.injective
      funext j
      simpa [Basis.equivFun_apply, Basis.coord_apply] using hv (.inr (.inr (ij,j)))
    have hDiagZero (i : Fin k) : Uc v i i = 0 ∧ Yc v i i = 0 := by
      have h := hB2zero i
      rw [hB2] at h
      exact ⟨congrFun h 0, congrFun h 1⟩
    have hPairZero (ij : Pairs) : Uc v ij.1.1 ij.1.2 = 0 ∧ Uc v ij.1.2 ij.1.1 = 0 ∧
        Yc v ij.1.1 ij.1.2 = 0 := by
      have h := hB3zero ij
      rw [hB3] at h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    have hUzero : Uc v = 0 := by
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hPairZero ⟨(i,j), h⟩).1
      · exact (hDiagZero i).1
      · exact (hPairZero ⟨(j,i), h⟩).2.1
    have hYzero : Yc v = 0 := by
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hPairZero ⟨(i,j), h⟩).2.2
      · exact (hDiagZero i).2
      · rw [← (hSym v).apply i j]
        exact (hPairZero ⟨(j,i), h⟩).2.2
    have hU : U v = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hQr hUzero
    have hV : V v = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hPr hVzero
    have hY : symOf v.2 = 0 := matrix_eq_zero_of_orthogonal_sandwich hQr hQr hYzero
    apply Prod.ext
    · simpa only [hVview, hU, Matrix.zero_mul, sub_zero] using hV
    · funext ij
      simpa only [symOf, Matrix.of_apply, dif_pos ij.2, Matrix.zero_apply, Pi.zero_apply] using
        congrArg (fun N : Weight k k => N ij.1.1 ij.1.2) hY
theorem nonprincipal_equilibrium_exponential_cone {τ T : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    (hT : 0 < T) {A : Weight n n} (hA : A.IsSymm) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) {p : InitialCoordinates k n}
    (heq : IsEquilibrium τ A (Matrix.of p.1, symOf p.2))
    (hwrong : (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c) :
    ∃ (m : ℕ) (r : Fin m → ℝ), Nonempty {i // ¬r i ≤ 0} ∧
      ∃ (e : InitialCoordinates k n ≃L[ℝ] (({i // r i ≤ 0} → ℝ) × ({i // ¬r i ≤ 0} → ℝ)))
        (b : ℝ), 1 < b ∧ ∀ v, ‖v.1‖ ≤ ‖v.2‖ →
          let w := e (NormedSpace.exp ℝ (T • fderiv ℝ (coordinateField τ A) p) (e.symm v))
          ‖w.1‖ ≤ ‖v.2‖ ∧ b * ‖v.2‖ ≤ ‖w.2‖ := by
  obtain ⟨m, e, r, hDiag⟩ := interior_jacobian_has_real_diagonal_coordinates hτ hhalf hA heq
  obtain ⟨v, η, hv, hη, hEig⟩ :=
    exists_positive_eigendirection_of_nonprincipal_equilibrium hτ hA hc heq hwrong
  have hNonzero : ∃ i, e v i ≠ 0 := by
    by_contra! h
    apply hv
    apply e.injective
    simpa only [map_zero] using funext h
  obtain ⟨i, hi⟩ := hNonzero
  have h := hDiag v i
  rw [hEig, map_smul, Pi.smul_apply, smul_eq_mul] at h
  have hi' : 0 < r i := (mul_right_cancel₀ hi h) ▸ hη
  exact ⟨m, r, ⟨⟨i, not_le_of_gt hi'⟩⟩,
    cone_of_real_diagonal_coordinates _ e r hDiag ⟨i, hi'⟩ hT⟩
end HebbianPCA
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace HebbianPCA
variable {k n : ℕ}
theorem nonprincipal_interior_basin_null {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    volume {x : InitialCoordinates k n | ∃ γ : ℝ → InitialCoordinates k n, γ 0 = x ∧
      (∀ t, 0 ≤ t → γ t ∈ admissibleCoordinates k n ∧
        HasDerivWithinAt γ (coordinateField τ A (γ t)) (Ici 0) t) ∧
      ∃ p, IsEquilibrium τ A (Matrix.of p.1, symOf p.2) ∧
        (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c ∧ Tendsto γ atTop (𝓝 p)} = 0 := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin n → ℝ)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (InitialCoordinates k n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin k → Fin n → ℝ)).prod
      (volume : Measure (UpperTriangular k → ℝ)))
    infer_instance
  let P : Set (InitialCoordinates k n) :=
    {p | IsEquilibrium τ A (Matrix.of p.1, symOf p.2) ∧
      (Matrix.of p.1, symOf p.2) ∉ principalEquilibria τ A c}
  have smooth (p : InitialCoordinates k n) (hp : p ∈ admissibleCoordinates k n) :
      ContDiffAt ℝ 1 (coordinateField τ A) p :=
    contDiffAt_coordinateField τ A p (show (symOf p.2).PosDef from hp).det_pos.ne'
  have hNull := null_basin_continuous_flow (volume : Measure (InitialCoordinates k n))
    (P := P) (isOpen_admissibleCoordinates k n) smooth (fun p hp => by
      obtain ⟨heq, hwrong⟩ := hp
      have hf := smooth p heq.1
      obtain ⟨S⟩ := exists_localFlowSegment hf
      have hField : coordinateField τ A p = 0 := by
        simp only [coordinateField, heq.2.1, heq.2.2]
        rfl
      obtain ⟨m, r, hUnstable, e, b, hb, hCone⟩ :=
        nonprincipal_equilibrium_exponential_cone hτ hhalf S.duration_pos
          (show A.IsSymm by simpa using hA.isHermitian.eq) hc heq hwrong
      letI : Nonempty {i : Fin m // ¬r i ≤ 0} := hUnstable
      have hder := S.timeMap_hasStrictFDerivAt hField (hf.hasStrictFDerivAt le_rfl)
        (show S.duration ∈ Icc 0 S.duration from ⟨S.duration_pos.le, le_rfl⟩)
      exact ⟨S, null_local_flow_trap volume Measure.addHaar Measure.addHaar S hder e hb hb
        (fun v hv => by simpa only [one_mul] using hCone v hv)⟩)
  simpa only [P, mem_setOf_eq, and_assoc] using hNull
end HebbianPCA
end
section
open MeasureTheory Set
namespace HebbianPCA
theorem null_of_interval_fibers {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {bad : Set E} {cover : Set (E × ℝ)} {a b : ℝ} (hab : a < b)
    (hnull : μ.prod volume cover = 0)
    (hfibers : ∀ x ∈ bad, ∀ t ∈ Ioo a b, (x, t) ∈ cover) : μ bad = 0 := by
  have hsub : bad ×ˢ Ioo a b ⊆ cover := fun p hp => hfibers p.1 hp.1 p.2 hp.2
  have hz := measure_mono_null hsub hnull
  rw [Measure.prod_prod, Real.volume_Ioo] at hz
  exact (mul_eq_zero.mp hz).resolve_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
end HebbianPCA
end
section
open Set MeasureTheory Filter
open scoped Topology Matrix
namespace HebbianPCA
variable {k n : ℕ}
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
  apply hx (Or.inr ?_)
  let γ (t : ℝ) := encodeWeights (W t) (M t)
  have decode (t : ℝ) (ht : 0 ≤ t) : symOf (γ t).2 = M t :=
    symOf_restrict_upper (by simpa using (hs t ht).1.isHermitian.eq)
  refine ⟨γ, ?_, ?_, y, hy ▸ heq, hy ▸ hwrong, ?_⟩
  · change encodeWeights (W 0) (M 0) = x
    rw [hW₀, hM₀]
    exact Prod.ext rfl (funext fun ij => dif_pos ij.2)
  · intro t ht
    have hd := decode t ht
    refine ⟨(show (symOf (γ t).2).PosDef by rw [hd]; exact (hs t ht).1), ?_⟩
    have hfeed : HasDerivWithinAt (fun s => (γ s).1)
        (fun i j => rhsW A (W t) (M t) i j) (Ici 0) t :=
      hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr ((hs t ht).2.1 i)
    have hlat : HasDerivWithinAt (fun s => (γ s).2)
        (fun ij : UpperTriangular k => rhsM τ A (W t) (M t) ij.1.1 ij.1.2) (Ici 0) t :=
      hasDerivWithinAt_pi.mpr fun ij => (hs t ht).2.2 ij.1.1 ij.1.2
    simpa only [coordinateField, hd] using hfeed.prodMk hlat
  · have enc : Continuous (fun z : State k n => encodeWeights z.1 z.2) :=
      continuous_fst.prodMk (continuous_pi fun ij =>
        (continuous_apply_apply ij.1.1 ij.1.2).comp continuous_snd)
    exact enc.continuousAt.tendsto.comp ht
end HebbianPCA
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace HebbianPCA
private theorem rate_le_desingularized_derivative {h dh g r a b θ : ℝ}
    (hh : 0 < h) (hg : 0 ≤ g) (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (hgrad : h ^ (1 - θ) ≤ b * (g + r)) (hdiss : a * (g ^ 2 + r ^ 2) ≤ -dh) :
    g + r ≤ (2 * b / (a * θ)) * (-(dh * θ * h ^ (θ - 1))) := by
  have hsquare : (g + r) ^ 2 ≤ 2 * (g ^ 2 + r ^ 2) := by
    nlinarith [sq_nonneg (g - r)]
  have hdsquare : (a / 2) * (g + r) ^ 2 ≤ -dh := by
    calc
      (a / 2) * (g + r) ^ 2 ≤ (a / 2) * (2 * (g ^ 2 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = a * (g ^ 2 + r ^ 2) := by ring
      _ ≤ -dh := hdiss
  have hthird : b * (g + r) ^ 2 ≤ (2 * b / a) * (-dh) := by
    calc
      b * (g + r) ^ 2 = (2 * b / a) * ((a / 2) * (g + r) ^ 2) := by
        field_simp [ha.ne']
        ring
      _ ≤ (2 * b / a) * (-dh) := mul_le_mul_of_nonneg_left hdsquare (by positivity)
  have hpow : h ^ (θ - 1) * h ^ (1 - θ) = 1 := by
    rw [← Real.rpow_add hh, show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero]
  have hnonneg : 0 ≤ h ^ (θ - 1) := Real.rpow_nonneg hh.le _
  calc
    g + r = h ^ (θ - 1) * (h ^ (1 - θ) * (g + r)) := by rw [← mul_assoc, hpow, one_mul]
    _ ≤ h ^ (θ - 1) * ((b * (g + r)) * (g + r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgrad (add_nonneg hg hr)) hnonneg
    _ = h ^ (θ - 1) * (b * (g + r) ^ 2) := by ring
    _ ≤ h ^ (θ - 1) * ((2 * b / a) * (-dh)) := mul_le_mul_of_nonneg_left hthird hnonneg
    _ = (2 * b / (a * θ)) * (-(dh * θ * h ^ (θ - 1))) := by
      field_simp [ha.ne', hθ.ne']
      ring
theorem finiteLength_of_corrected_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x dx : ℝ → E} {h dh g r : ℝ → ℝ} {t₀ a b θ L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hx : ∀ t ∈ Ici t₀, HasDerivAt x (dx t) t)
    (hxm : AEStronglyMeasurable dx (volume.restrict (Ioi t₀)))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt h (dh t) t)
    (hpos : ∀ t ∈ Ici t₀, 0 < h t) (hlim : Tendsto h atTop (𝓝 0))
    (hg : ∀ t ∈ Ici t₀, 0 ≤ g t) (hr : ∀ t ∈ Ici t₀, 0 ≤ r t)
    (hgrad : ∀ t ∈ Ici t₀, h t ^ (1 - θ) ≤ b * (g t + r t))
    (hdiss : ∀ t ∈ Ici t₀, a * (g t ^ 2 + r t ^ 2) ≤ -(dh t))
    (hspeed : ∀ t ∈ Ici t₀, ‖dx t‖ ≤ L * (g t + r t)) :
    IntegrableOn (fun t => ‖dx t‖) (Ioi t₀) ∧ ∃ p : E, Tendsto x atTop (𝓝 p) := by
  let ψ := fun t => -(h t ^ θ)
  let dψ := fun t => -(dh t * θ * h t ^ (θ - 1))
  have hψ (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt ψ (dψ t) t :=
    ((hderiv t ht).rpow_const (Or.inl (hpos t ht).ne')).neg
  have hdψnonneg (t : ℝ) (ht : t ∈ Ioi t₀) : 0 ≤ dψ t := by
    have ht' : t ∈ Ici t₀ := mem_Ici.mpr (mem_Ioi.mp ht).le
    have hdissnonneg : 0 ≤ a * (g t ^ 2 + r t ^ 2) := by positivity
    have hdh : dh t ≤ 0 := neg_nonneg.mp (hdissnonneg.trans (hdiss t ht'))
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hdh hθ.le) (Real.rpow_nonneg (hpos t ht').le _))
  have hψlim : Tendsto ψ atTop (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.comp hlim
    simpa only [ψ, Function.comp_def, Real.zero_rpow hθ.ne', neg_zero] using hp.neg
  have hint : IntegrableOn dψ (Ioi t₀) :=
    integrableOn_Ioi_deriv_of_nonneg' hψ hdψnonneg hψlim
  let C := L * (2 * b / (a * θ))
  have hmajor : IntegrableOn (fun t => C * dψ t) (Ioi t₀) := hint.const_mul _
  have hae : ∀ᵐ t ∂volume.restrict (Ioi t₀), ‖dx t‖ ≤ C * dψ t := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : t ∈ Ici t₀ := mem_Ici.mpr (mem_Ioi.mp ht).le
    have hrate := rate_le_desingularized_derivative (hpos t ht') (hg t ht') (hr t ht')
      ha hb hθ (hgrad t ht') (hdiss t ht')
    apply (hspeed t ht').trans
    simpa only [C, dψ, mul_assoc] using mul_le_mul_of_nonneg_left hrate hL
  have hdxint : IntegrableOn dx (Ioi t₀) := hmajor.mono' hxm hae
  exact ⟨hdxint.norm, _, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hx t (mem_Ici.mpr (mem_Ioi.mp ht).le)) hdxint⟩
theorem finiteLength_of_exponential_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x dx : ℝ → E} {energy dEnergy g : ℝ → ℝ}
    {t₀ ℓ a b c θ β L : ℝ} (ht₀ : 0 ≤ t₀) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hβ : 0 < β) (hL : 0 ≤ L)
    (hx : ∀ t ∈ Ici t₀, HasDerivAt x (dx t) t)
    (hxm : AEStronglyMeasurable dx (volume.restrict (Ioi t₀)))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt energy (dEnergy t) t)
    (hlim : Tendsto energy atTop (𝓝 ℓ)) (hg : ∀ t ∈ Ici t₀, 0 ≤ g t)
    (hgrad : ∀ t ∈ Ici t₀, |energy t - ℓ| ^ (1 - θ) ≤ b * g t)
    (hdiss : ∀ t ∈ Ici t₀, dEnergy t ≤ -a * g t ^ 2 + c * Real.exp (-(2 * β) * t))
    (hspeed : ∀ t ∈ Ici t₀, ‖dx t‖ ≤ L * (g t + Real.exp (-β * t))) :
    IntegrableOn (fun t => ‖dx t‖) (Ioi t₀) ∧ ∃ p : E, Tendsto x atTop (𝓝 p) := by
  let δ := (c + 1) / (2 * β)
  let r := fun t : ℝ => Real.exp (-β * t)
  let h := fun t : ℝ => energy t - ℓ + δ * Real.exp (-(2 * β) * t)
  let dh := fun t : ℝ => dEnergy t - (c + 1) * Real.exp (-(2 * β) * t)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdecay (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(2 * β) * s))
      (Real.exp (-(2 * β) * t) * (-(2 * β))) t := by
    simpa only [mul_comm] using (hasDerivAt_mul_const (x := t) (-(2 * β))).exp
  have hhderiv (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt h (dh t) t := by
    convert ((hderiv t ht).sub_const ℓ).add ((hdecay t).const_mul δ) using 1
    dsimp [dh, δ]
    field_simp [hβ.ne']
    ring
  have hr_sq (t : ℝ) : r t ^ 2 = Real.exp (-(2 * β) * t) := by
    dsimp [r]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hhdecay (t : ℝ) (ht : t ∈ Ici t₀) : a * g t ^ 2 + r t ^ 2 ≤ -(dh t) := by
    rw [hr_sq]
    dsimp [dh]
    linarith only [hdiss t ht]
  have hhlim : Tendsto h atTop (𝓝 0) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (-(2 * β) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(2 * β) < 0))
    simpa [h] using (hlim.sub_const ℓ).add (hExp.const_mul δ)
  have hhanti : StrictAntiOn h (Ici t₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t ht => (hhderiv t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : t ∈ Ici t₀ := interior_subset ht
    rw [(hhderiv t ht').deriv]
    have hpositive : 0 < a * g t ^ 2 + r t ^ 2 := by dsimp [r]; positivity
    linarith only [hpositive, hhdecay t ht']
  have hhnonneg (t : ℝ) (ht : t ∈ Ici t₀) : 0 ≤ h t := by
    apply le_of_tendsto hhlim
    filter_upwards [Ioi_mem_atTop t] with s hs
    have hs' : s ∈ Ici t₀ := mem_Ici.mpr ((mem_Ici.mp ht).trans hs.le)
    exact (hhanti ht hs' hs).le
  have hhpos (t : ℝ) (ht : t ∈ Ici t₀) : 0 < h t := by
    have hs : t < t + 1 := by linarith
    have hs' : t + 1 ∈ Ici t₀ := mem_Ici.mpr ((mem_Ici.mp ht).trans hs.le)
    exact (hhnonneg (t + 1) hs').trans_lt (hhanti ht hs' hs)
  have hα : 0 < 1 - θ := by linarith
  let B := max b (δ ^ (1 - θ))
  have hB : 0 < B := hb.trans_le (le_max_left _ _)
  have hhgrad (t : ℝ) (ht : t ∈ Ici t₀) : h t ^ (1 - θ) ≤ B * (g t + r t) := by
    let e := Real.exp (-(2 * β) * t)
    have hsum : h t ≤ |energy t - ℓ| + δ * e := by
      exact add_le_add_right (le_abs_self _) _
    have ht' : 0 ≤ t := ht₀.trans (mem_Ici.mp ht)
    have hexp : e ^ (1 - θ) ≤ r t := by
      dsimp [e, r]
      rw [← Real.exp_mul, Real.exp_le_exp]
      have hmul : 0 ≤ (β * t) * (1 - 2 * θ) := by
        exact mul_nonneg (mul_nonneg hβ.le ht') (by linarith)
      nlinarith only [hmul]
    calc
      h t ^ (1 - θ) ≤ (|energy t - ℓ| + δ * e) ^ (1 - θ) :=
        Real.rpow_le_rpow (hhpos t ht).le hsum hα.le
      _ ≤ |energy t - ℓ| ^ (1 - θ) + (δ * e) ^ (1 - θ) :=
        Real.rpow_add_le_add_rpow (abs_nonneg _) (mul_nonneg hδ.le (Real.exp_nonneg _))
          hα.le (by linarith)
      _ ≤ b * g t + δ ^ (1 - θ) * r t := by
        rw [Real.mul_rpow hδ.le (Real.exp_nonneg _)]
        exact add_le_add (hgrad t ht) (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hδ.le _))
      _ ≤ B * (g t + r t) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg t ht))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  refine finiteLength_of_corrected_energy (a := min a 1) (b := B) (θ := θ)
    (lt_min ha zero_lt_one) hB hθ hL hx hxm hhderiv hhpos hhlim hg
    (fun _ _ => Real.exp_nonneg _) hhgrad ?_ hspeed
  intro t ht
  rw [mul_add]
  have hrate : min a 1 * r t ^ 2 ≤ r t ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg (r t))
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg (g t))) hrate).trans
    (hhdecay t ht)
end HebbianPCA
end
section
open Filter Set
open scoped Topology
namespace HebbianPCA
theorem energy_limit_and_residual_zero {H J g : ℝ → ℝ} {T a b C m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ici T, HasDerivAt H (J t) t) (hlower : ∀ t ∈ Ici T, m ≤ H t)
    (hg : UniformContinuousOn g (Ici T)) (hpos : ∀ t ∈ Ici T, 0 ≤ g t)
    (hdis : ∀ t ∈ Ici T, J t ≤ -(a * (g t)^2) + C * Real.exp (-b*t)) :
    ∃ ℓ : ℝ, Tendsto H atTop (𝓝 ℓ) ∧ Tendsto g atTop (𝓝 0) := by
  classical
  let z (t : ℝ) := (C/b)*Real.exp (-b*t)
  let E (t : ℝ) := H t + z t
  let dE (t : ℝ) := J t - C * Real.exp (-b*t)
  have dz (t : ℝ) : HasDerivAt z (-(C*Real.exp (-b*t))) t := by
    convert (((hasDerivAt_id t).const_mul (-b)).exp.const_mul (C/b)) using 1
    dsimp
    field_simp
    ring
  have d (t : ℝ) (ht : T ≤ t) : HasDerivAt E (dE t) t := (hd t ht).add (dz t)
  have hrate (t : ℝ) (ht : T ≤ t) : dE t ≤ -(a*(g t)^2) := by
    dsimp [dE]; linarith only [hdis t ht]
  have hanti : AntitoneOn E (Ici T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hrate t (interior_subset ht)).trans (neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _))))
  let Q (t : ℝ) := E (max T t)
  have hantiQ : Antitone Q := fun x y h => hanti (show T ≤ max T x from le_max_left _ _)
    (show T ≤ max T y from le_max_left _ _) (max_le_max_left _ h)
  have hbounded : BddBelow (range Q) := by
    refine ⟨m,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hlower _ (show T ≤ max T t from le_max_left _ _)).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hC hb.le) (Real.exp_nonneg _)))
  let ℓ := ⨅ t, Q t
  have hE : Tendsto E atTop (𝓝 ℓ) := (tendsto_atTop_ciInf hantiQ hbounded).congr'
    ((eventually_ge_atTop T).mono fun t ht => by simp [Q,max_eq_right ht])
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).const_mul (C/b)
  refine ⟨ℓ,by simpa [E] using hE.sub hz,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff_le.mp hg (ε/2) (by linarith)
  let s := a * (ε/2)^2
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨t₁,ht₁⟩ := Metric.tendsto_atTop.mp hE (s*δ/3) (by positivity)
  refine ⟨max t₁ T,fun t ht => ?_⟩
  have htT := (le_max_right t₁ T).trans ht
  have htt := (le_max_left t₁ T).trans ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hpos t htT)]
  by_contra! bad
  have nonpos (u : ℝ) (hu : u ∈ Icc t (t+δ)) : dE u + s ≤ 0 := by
    have h := huc t htT u (htT.trans hu.1) (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1)]; linarith [hu.2])
    rw [Real.dist_eq,abs_le] at h
    have hh : ε/2 ≤ g u := by linarith only [h.2,bad]
    have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ ε/2) hh 2) ha.le
    exact (add_le_add (hrate u (htT.trans hu.1)) hs').trans_eq (neg_add_cancel _)
  let P (u : ℝ) := E u + s*u
  have dP (u : ℝ) (hu : u ∈ Icc t (t+δ)) : HasDerivAt P (dE u + s) u :=
    (d u (htT.trans hu.1)).add (by simpa using (hasDerivAt_id u).const_mul s)
  have hP : AntitoneOn P (Icc t (t+δ)) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun u hu => (dP u hu).continuousAt.continuousWithinAt)
    (fun u hu => (dP u (interior_subset hu)).hasDerivWithinAt) (fun u hu => nonpos u (interior_subset hu))
  have hle : t ≤ t+δ := le_add_of_nonneg_right hδ.le
  have gap := hP (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have h₁ := ht₁ t htt
  have h₂ := ht₁ (t+δ) (htt.trans hle)
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  change E (t+δ) + s*(t+δ) ≤ E t + s*t at gap
  rw [mul_add] at gap
  have drop : s*δ ≤ E t - E (t+δ) := by linarith only [gap]
  have small := sub_lt_sub h₁.2 h₂.1
  have pos := mul_pos hs hδ
  have impossible (u x y l : ℝ) (hu : 0 < u) (h₁ : u ≤ x-y)
      (h₂ : x-l-(y-l) < u/3 - -(u/3)) : False := by linarith
  exact impossible _ _ _ _ pos drop small
theorem uniform_tail_gap_of_compact {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {x : ℝ → X} (hx : ∀ᶠ t in atTop, x t ∈ K)
    {gap g : ℝ → ℝ}
    (hloc : ∀ p ∈ K, MapClusterPt p atTop x → ∃ c : ℝ,
      ∀ᶠ t in atTop ⊓ comap x (𝓝 p), gap t ≤ c * (g t)^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, gap t ≤ c * (g t)^2 := by
  classical
  by_contra hno
  have hbad (n : ℕ) : ∃ t : ℝ, n ≤ t ∧ x t ∈ K ∧ ((n:ℝ)+1)*(g t)^2 < gap t := by
    have hfreq : ∃ᶠ t in atTop, ¬ gap t ≤ ((n:ℝ)+1)*(g t)^2 :=
      fun h => hno ⟨(n:ℝ)+1,by positivity,by simpa using h⟩
    obtain ⟨t,ht,hx⟩ := frequently_atTop.1 (hfreq.and_eventually hx) (n:ℝ)
    exact ⟨t,ht,hx.2,lt_of_not_ge hx.1⟩
  choose u htime hin hfail using hbad
  obtain ⟨p,hp,φ,hφ,hconv⟩ := hK.tendsto_subseq hin
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono htime tendsto_natCast_atTop_atTop
  have ht := hu.comp hφ.tendsto_atTop
  have hc : Tendsto (x ∘ (u ∘ φ)) atTop (𝓝 p) := hconv
  obtain ⟨c,hl⟩ := hloc p hp (hc.mapClusterPt.of_comp ht)
  have hboth : Tendsto (u ∘ φ) atTop (atTop ⊓ comap x (𝓝 p)) :=
    le_inf ht (tendsto_comap_iff.mpr hc)
  have hbound := hboth.eventually hl
  have hlarge : ∀ᶠ j in atTop, c ≤ (φ j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop c
  obtain ⟨j,hj,hj'⟩ := (hbound.and hlarge).exists
  exact (not_lt_of_ge (hj.trans (mul_le_mul_of_nonneg_right
    (hj'.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)))) (hfail (φ j))
theorem finiteLength_of_compact_gradient {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {x dx : ℝ → E} {z : ℝ → X} {H g : X → ℝ} {J : ℝ → ℝ} {T a b C L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : ∀ t ∈ Ici T, z t ∈ K) (hcH : ContinuousOn H K) (hcg : ContinuousOn g K)
    (huc : UniformContinuousOn (g ∘ z) (Ici T)) (hpos : ∀ t ∈ Ici T, 0 ≤ g (z t))
    (hd : ∀ t ∈ Ici T, HasDerivAt x (dx t) t) (he : ∀ t ∈ Ici T, HasDerivAt (H ∘ z) (J t) t)
    (hdis : ∀ t ∈ Ici T, J t ≤ -(a * g (z t)^2) + C * Real.exp (-(2*b)*t))
    (hspeed : ∀ t ∈ Ici T, ‖dx t‖ ≤ L * (g (z t) + Real.exp (-b*t)))
    (hgap : ∀ p ∈ K, g p = 0 → ∃ c : ℝ, ∀ᶠ t in atTop ⊓ comap z (𝓝 p),
      |H (z t) - H p| ≤ c * (g (z t))^2) :
    (∃ T' : ℝ, MeasureTheory.IntegrableOn (fun t => ‖dx t‖) (Ioi T')) ∧
      (∃ w : E, Tendsto x atTop (𝓝 w)) ∧ Tendsto (g ∘ z) atTop (𝓝 0) := by
  obtain ⟨m,hm₀,hm⟩ := hK.exists_isMinOn ⟨_,hz T left_mem_Ici⟩ hcH
  obtain ⟨ℓ,hℓ,hg⟩ := energy_limit_and_residual_zero (g := g ∘ z) ha (mul_pos two_pos hb)
    hC he (fun t ht => hm (hz t ht)) huc hpos hdis
  have hmem := (eventually_ge_atTop T).mono hz
  obtain ⟨c,hc,hbound⟩ := uniform_tail_gap_of_compact hK hmem (gap := fun t => |H (z t)-ℓ|)
    (g := g ∘ z) (fun p hp hcluster => by
      let F := atTop ⊓ comap z (𝓝 p)
      haveI : NeBot F := neBot_inf_comap_iff_map.mpr (by rwa [inf_comm])
      have hto : Tendsto z F (𝓝[K] p) := tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_comap.mono_left inf_le_right, hmem.filter_mono inf_le_left⟩
      have hgp : g p = 0 := tendsto_nhds_unique ((hcg p hp).tendsto.comp hto) (hg.mono_left inf_le_left)
      have hep : H p = ℓ := tendsto_nhds_unique ((hcH p hp).tendsto.comp hto) (hℓ.mono_left inf_le_left)
      simpa [hep] using hgap p hp hgp)
  obtain ⟨T',hT'⟩ := eventually_atTop.mp hbound
  let T₁ := max 0 (max T T')
  have htT : T ≤ T₁ := (le_max_left T T').trans (le_max_right _ _)
  have htT' : T' ≤ T₁ := (le_max_right T T').trans (le_max_right _ _)
  have hgd (t : ℝ) (ht : T₁ ≤ t) : |(H ∘ z) t - ℓ| ^ (1-(1/2:ℝ)) ≤ Real.sqrt c * (g ∘ z) t := by
    rw [show 1-(1/2:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
    simpa only [Function.comp_apply,Real.sqrt_mul hc.le,Real.sqrt_sq (hpos t (htT.trans ht))] using
      Real.sqrt_le_sqrt (hT' t (htT'.trans ht))
  have hmDx : MeasureTheory.AEStronglyMeasurable dx (MeasureTheory.volume.restrict (Ioi T₁)) :=
    (aestronglyMeasurable_deriv x _).congr ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => (hd t (htT.trans (mem_Ioi.mp ht).le)).deriv))
  obtain ⟨hint,hw⟩ := finiteLength_of_exponential_error (t₀ := T₁) (θ := 1/2)
    (le_max_left _ _) ha (Real.sqrt_pos.mpr hc) hC (by norm_num) le_rfl hb hL
    (fun t ht => hd t (htT.trans ht)) hmDx (fun t ht => he t (htT.trans ht)) hℓ
    (fun t ht => hpos t (htT.trans ht)) hgd (fun t ht => by
      simpa only [neg_mul] using hdis t (htT.trans ht)) (fun t ht => hspeed t (htT.trans ht))
  exact ⟨⟨T₁,hint⟩,hw,hg⟩
end HebbianPCA
end
section
open Set
open scoped BigOperators Matrix
namespace HebbianPCA
variable {k n : ℕ}
theorem trace_inv_sub_mul_sq_sub {M N : Weight k k} (hM : M.PosDef) (hN : N.PosDef) :
    Matrix.trace ((M⁻¹ - N⁻¹) * (M * M - N * N)) =
      -Matrix.trace ((M - N)ᵀ * M⁻¹ * (M - N)) -
        Matrix.trace ((M - N)ᵀ * N⁻¹ * (M - N)) := by
  let Δ := M - N
  change _ = -Matrix.trace (Δᵀ * M⁻¹ * Δ) - Matrix.trace (Δᵀ * N⁻¹ * Δ)
  have hΔ : Δᵀ = Δ := by
    have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    simp only [Δ, Matrix.transpose_sub, hMs, hNs]
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hNd : IsUnit N.det := hN.det_pos.ne'.isUnit
  have hInv : M⁻¹ - N⁻¹ = -(M⁻¹ * Δ * N⁻¹) := by
    simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul M hMd, one_mul,
      Matrix.mul_nonsing_inv_cancel_right N _ hNd, neg_sub]
  have hSq : M * M - N * N = N * Δ + Δ * M := by
    dsimp [Δ]
    noncomm_ring
  have hLeft : M⁻¹ * Δ * N⁻¹ * (N * Δ) = M⁻¹ * Δ * Δ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right N _ hNd]
  have hTraceRight : Matrix.trace (M⁻¹ * Δ * N⁻¹ * (Δ * M)) =
      Matrix.trace (Δ * N⁻¹ * Δ) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ M,
      ← Matrix.mul_assoc M (M⁻¹ * Δ * N⁻¹) Δ,
      ← Matrix.mul_assoc M (M⁻¹ * Δ) N⁻¹,
      Matrix.mul_nonsing_inv_cancel_left M _ hMd]
  rw [hInv, hSq, Matrix.neg_mul, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add,
    hLeft, Matrix.trace_mul_cycle, hTraceRight, hΔ, neg_add_rev, sub_eq_add_neg, add_comm]
noncomputable def potential (τ : ℝ) (A : Weight n n) (W : Weight k n) (M N : Weight k k) : ℝ :=
  (1 / 2) * Matrix.trace (W * A⁻¹ * Wᵀ) - (2 * τ) * Matrix.trace M - (1 - 2 * τ) * Matrix.trace N
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n : ℕ}
theorem square_weighted_mean_defect (q : ℝ) (N S : Weight k k) :
    q • (N * N) + (1 - q) • (S * S) - (q • N + (1 - q) • S) * (q • N + (1 - q) • S) =
      (q * (1 - q)) • ((N - S) * (N - S)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_sub]
  module
theorem polar_rectangular_gram {R : Weight k k} (hR : R.PosDef) (Y : Weight k n)
    (hSquare : Y * Yᵀ = R * R) :
    let Q := R⁻¹ * Y
    Q * Qᵀ = 1 ∧ Y * Qᵀ = R := by
  have hSym : R⁻¹ᵀ = R⁻¹ := by simpa using hR.inv.isHermitian.eq
  have hd := hR.det_pos.ne'.isUnit
  constructor
  · simp only [Matrix.transpose_mul, hSym]
    rw [Matrix.mul_assoc R⁻¹ Y (Yᵀ * R⁻¹), ← Matrix.mul_assoc Y Yᵀ R⁻¹, hSquare,
      Matrix.mul_nonsing_inv_cancel_right R R hd, Matrix.nonsing_inv_mul R hd]
  · rw [Matrix.transpose_mul, hSym, ← Matrix.mul_assoc Y Yᵀ R⁻¹, hSquare,
      Matrix.mul_nonsing_inv_cancel_right R R hd]
theorem endpoint_potential_square {A : Weight n n} (hA : A.PosDef) (Y Q : Weight k n) {R : Weight k k}
    (hYQ : Y * Qᵀ = R) :
    (1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R =
      (1 / 2 : ℝ) * Matrix.trace ((Y * A⁻¹ - Q) * A * (Y * A⁻¹ - Q)ᵀ) -
        (1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q)) := by
  let L := Y * A⁻¹
  have hInv : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hLA : L * A = Y := Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit
  have hALt : A * Lᵀ = Yᵀ := by
    simpa only [Matrix.transpose_mul, hAs] using congrArg Matrix.transpose hLA
  have hQQ : Matrix.trace (Q * A * Qᵀ) = Matrix.trace (A * (Qᵀ * Q)) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (Qᵀ * Q) A]
  have hQY : Matrix.trace (Q * Yᵀ) = Matrix.trace R := by
    rw [← Matrix.trace_transpose (Q * Yᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, hYQ]
  have hLL : Matrix.trace (L * A * Lᵀ) = Matrix.trace (Y * A⁻¹ * Yᵀ) := by
    rw [hLA, show Lᵀ = A⁻¹ * Yᵀ by simp only [L, Matrix.transpose_mul, hInv], Matrix.mul_assoc]
  have hLQ : Matrix.trace (L * A * Qᵀ) = Matrix.trace R := by rw [hLA, hYQ]
  have hQL : Matrix.trace (Q * A * Lᵀ) = Matrix.trace R := by rw [Matrix.mul_assoc, hALt, hQY]
  change _ = (1 / 2 : ℝ) * Matrix.trace ((L - Q) * A * (L - Q)ᵀ) - _
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    hLL, hLQ, hQL, hQQ]
  ring
private theorem trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i, (hM.eigenvalues i) ^ p := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let D := Matrix.diagonal hM.eigenvalues
  have hU : star U * U = 1 := unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUt : U * star U = 1 := unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hSpec : M = U * D * star U := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, U, D] using hM.spectral_theorem
  have hc : SemiconjBy U D M := by
    change U * D = M * U
    rw [hSpec, Matrix.mul_assoc (U * D) (star U) U, hU, Matrix.mul_one]
  have hp : M ^ p = U * D ^ p * star U := by
    have hp := congrArg (fun X : Matrix ι ι ℝ => X * star U) (hc.pow_right p).eq
    change U * D ^ p * star U = M ^ p * U * star U at hp
    rw [Matrix.mul_assoc (M ^ p) U (star U), hUt, Matrix.mul_one] at hp
    exact hp.symm
  rw [hp, Matrix.trace_mul_cycle U (D ^ p) (star U), hU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]
private theorem eigenvalues_le_one_of_complement_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hComp : (1 - M).PosSemidef) (i : ι) :
    hM.eigenvalues i ≤ 1 := by
  let v : ι → ℝ := hM.eigenvectorBasis i
  have hv : v ≠ 0 := hM.eigenvectorBasis.orthonormal.ne_zero i
  have he : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
  have hf := hComp.2 v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hf
  have hp : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).2 v hv
  have hprod : 0 ≤ (1 - hM.eigenvalues i) * dotProduct (star v) v := by
    simpa only [sub_mul, one_mul] using hf
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hp)
private theorem round_unit_interval {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |x - ((if (1 / 2 : ℝ) ≤ x then (1 : ℕ) else 0) : ℝ)| ≤ 2 * (x - x ^ 2) := by
  by_cases hh : (1 / 2 : ℝ) ≤ x
  · simp only [if_pos hh, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2 * x - 1 by linarith only [hh])]
  · simp only [if_neg hh, Nat.cast_zero, sub_zero, abs_of_nonneg hx]
    have hh' : x ≤ 1 / 2 := (lt_of_not_ge hh).le
    nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith only [hh'])]
theorem exists_nat_trace_rounding {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hComp : (1 - M).PosSemidef) :
    ∃ m : ℕ, |Matrix.trace M - (m : ℝ)| ≤ 2 * Matrix.trace (M - M * M) := by
  let e := hM.isHermitian.eigenvalues
  let digit (i : ι) : ℕ := if (1 / 2 : ℝ) ≤ e i then 1 else 0
  have ht : Matrix.trace M = ∑ i, e i := by
    simpa only [pow_one, e] using trace_pow_eq_sum_eigenvalues hM.isHermitian 1
  have ht₂ : Matrix.trace (M * M) = ∑ i, (e i) ^ 2 := by
    simpa only [pow_two, e] using trace_pow_eq_sum_eigenvalues hM.isHermitian 2
  refine ⟨∑ i, digit i, ?_⟩
  rw [Matrix.trace_sub, ht, ht₂, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |e i - (digit i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * (e i - e i ^ 2) := Finset.sum_le_sum fun i _ => by
      simpa only [e, digit, Nat.cast_ite, Nat.cast_zero] using
        round_unit_interval (hM.eigenvalues_nonneg i) (eigenvalues_le_one_of_complement_psd hM.1 hComp i)
    _ = _ := by rw [Finset.mul_sum]
private theorem nat_eq_of_abs_cast_sub_lt_one {m p : ℕ} (h : |(m : ℝ) - (p : ℝ)| < 1) : m = p := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hm | hp
  · have hs : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    linarith only [hs, (abs_lt.mp h).1]
  · have hs : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
    linarith only [hs, (abs_lt.mp h).2]
theorem abs_trace_gap_le_trace_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hM : M.PosSemidef) (hMcomp : (1 - M).PosSemidef)
    (hP : P.PosSemidef) (hPcomp : (1 - P).PosSemidef) (hIdem : P * P = P)
    (hClose : |Matrix.trace M - Matrix.trace P| < 1 / 4)
    (hDefect : 2 * Matrix.trace (M - M * M) < 1 / 4) :
    |Matrix.trace M - Matrix.trace P| ≤ 2 * Matrix.trace (M - M * M) := by
  obtain ⟨m, hm⟩ := exists_nat_trace_rounding hM hMcomp
  obtain ⟨p, hp⟩ := exists_nat_trace_rounding hP hPcomp
  rw [hIdem, sub_self, Matrix.trace_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hp
  have hnear : |(m : ℝ) - (p : ℝ)| < 1 := by
    rw [← hp]
    calc
      |(m : ℝ) - Matrix.trace P| ≤ |(m : ℝ) - Matrix.trace M| + |Matrix.trace M - Matrix.trace P| :=
        abs_sub_le _ _ _
      _ < 1 := by rw [abs_sub_comm (m : ℝ) (Matrix.trace M)]; linarith only [hm, hClose, hDefect]
  simpa only [nat_eq_of_abs_cast_sub_lt_one hnear, hp] using hm
private theorem posSemidef_of_symmetric_idempotent {P : Weight n n} (hSym : P.IsSymm)
    (hIdem : P * P = P) : P.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSym.eq, hIdem] using
    Matrix.posSemidef_conjTranspose_mul_self P
private theorem projection_complement_posSemidef {P : Weight n n} (hSym : P.IsSymm)
    (hIdem : P * P = P) : (1 - P).PosSemidef := by
  apply posSemidef_of_symmetric_idempotent (Matrix.isSymm_one.sub hSym)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hIdem]
  abel
private theorem sum_subtype_univ_eq_sum_filter {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    (∑ i : {i // p i}, f i.1) = ∑ i ∈ Finset.univ.filter p, f i := by
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ι)) (p := p) f)
private theorem sum_over_eigenvalue_blocks (e : Fin n → ℝ) (f : ℝ → Fin n → ℝ) :
    (∑ t ∈ Finset.univ.image e, ∑ i : {i // e i = t}, f t i.1) = ∑ i, f (e i) i := by
  classical
  calc
    _ = ∑ t ∈ Finset.univ.image e, ∑ i ∈ Finset.univ.filter (fun i => e i = t), f t i :=
      Finset.sum_congr rfl fun t _ => sum_subtype_univ_eq_sum_filter _ _
    _ = ∑ t ∈ Finset.univ.image e, ∑ i ∈ Finset.univ.filter (fun i => e i = t), f (e i) i := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_congr rfl fun i hi => congrArg (fun z => f z i) (Finset.mem_filter.1 hi).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem e hi) fun i => f (e i) i
private theorem submatrix_projection_of_offBlock_zero {P : Weight n n} (hIdem : P * P = P)
    (p : Fin n → Prop) [DecidablePred p] (hCross : ∀ i j, p i → ¬ p j → P i j = 0) :
    let B := P.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1)
    B * B = B := by
  dsimp only
  ext i j
  change (∑ a : {i // p i}, P i.1 a.1 * P a.1 j.1) = P i.1 j.1
  have hfull := congrArg (fun M : Weight n n => M i.1 j.1) hIdem
  change (∑ a, P i.1 a * P a j.1) = P i.1 j.1 at hfull
  have hsplit := Fintype.sum_subtype_add_sum_subtype p (fun a => P i.1 a * P a j.1)
  have hOut : (∑ a : {i // ¬ p i}, P i.1 a.1 * P a.1 j.1) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hCross _ _ i.2 a.2, zero_mul]
  rw [hOut, add_zero, hfull] at hsplit
  exact hsplit
theorem trace_submatrix_projection_defect {P : Weight n n} (hSym : P.IsSymm) (hIdem : P * P = P)
    (p : Fin n → Prop) [DecidablePred p] :
    let B := P.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1)
    Matrix.trace (B - B * B) = ∑ i : {i // p i}, ∑ j : {j // ¬ p j}, P i.1 j.1 ^ 2 := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hs (j : Fin n) : P j i.1 = P i.1 j := congrArg (fun M : Weight n n => M i.1 j) hSym.eq
  have hfull := congrArg (fun M : Weight n n => M i.1 i.1) hIdem
  change (∑ a, P i.1 a * P a i.1) = P i.1 i.1 at hfull
  have hsplit := Fintype.sum_subtype_add_sum_subtype p (fun a => P i.1 a * P a i.1)
  rw [hfull] at hsplit
  have hsplit' : (∑ j : {j // p j}, P i.1 j.1 * P j.1 i.1) +
      (∑ j : {j // ¬ p j}, P i.1 j.1 ^ 2) = P i.1 i.1 := by
    simpa only [hs, pow_two] using hsplit
  linarith only [hsplit']
private def eigBlock (e : Fin n → ℝ) (z : ℝ) (P : Weight n n) :
    Matrix {i : Fin n // e i = z} {i : Fin n // e i = z} ℝ :=
  P.submatrix Subtype.val Subtype.val
private theorem eigBlock_projector_psd {P : Weight n n} (hSym : P.IsSymm) (hIdem : P * P = P)
    (e : Fin n → ℝ) (z : ℝ) :
    (eigBlock e z P).PosSemidef ∧ (1 - eigBlock e z P).PosSemidef := by
  classical
  refine ⟨(posSemidef_of_symmetric_idempotent hSym hIdem).submatrix Subtype.val, ?_⟩
  let f (i : {i // e i = z}) : Fin n := i.1
  have h := (projection_complement_posSemidef hSym hIdem).submatrix f
  change (((1 : Weight n n).submatrix f f) - P.submatrix f f).PosSemidef at h
  rw [Matrix.submatrix_one f Subtype.val_injective] at h
  exact h
private theorem eigBlock_projector_of_commutes {P : Weight n n} (hIdem : P * P = P)
    (e : Fin n → ℝ) (hcomm : Matrix.diagonal e * P = P * Matrix.diagonal e) (z : ℝ) :
    eigBlock e z P * eigBlock e z P = eigBlock e z P := by
  classical
  apply submatrix_projection_of_offBlock_zero hIdem (fun i => e i = z)
  intro i j hi hj
  have h := congrArg (fun M : Weight n n => M i j) hcomm
  change (Matrix.diagonal e * P) i j = (P * Matrix.diagonal e) i j at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hne : e i - e j ≠ 0 := sub_ne_zero.mpr fun h' => hj (h'.symm.trans hi)
  have hz : (e i - e j) * P i j = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hz).resolve_left hne
private theorem trace_diagonal_mul_eq_sum_blocks (e : Fin n → ℝ) (P : Weight n n) :
    Matrix.trace (Matrix.diagonal e * P) =
      ∑ z ∈ Finset.univ.image e, z * Matrix.trace (eigBlock e z P) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, eigBlock, Matrix.submatrix_apply]
  simp_rw [Finset.mul_sum]
  exact (sum_over_eigenvalue_blocks e (fun z i => z * P i i)).symm
private theorem trace_block_defects_eq_offBlock (e : Fin n → ℝ) {P : Weight n n}
    (hSym : P.IsSymm) (hIdem : P * P = P) :
    (∑ z ∈ Finset.univ.image e, Matrix.trace (eigBlock e z P - eigBlock e z P * eigBlock e z P)) =
      ∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2 := by
  classical
  calc
    _ = ∑ z ∈ Finset.univ.image e, ∑ i : {i // e i = z}, ∑ j : {j // ¬ e j = z}, P i.1 j.1 ^ 2 :=
      Finset.sum_congr rfl fun z _ => trace_submatrix_projection_defect hSym hIdem (fun i => e i = z)
    _ = ∑ z ∈ Finset.univ.image e, ∑ i : {i // e i = z}, ∑ j : Fin n,
        if z = e j then 0 else P i.1 j ^ 2 := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_subtype_univ_eq_sum_filter (fun j : Fin n => ¬ e j = z) (fun j => P i.1 j ^ 2),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : e j = z
      · rw [if_neg (fun hne : ¬ e j = z => hne hz), if_pos hz.symm]
      · rw [if_pos hz, if_neg (Ne.symm hz)]
    _ = _ := sum_over_eigenvalue_blocks e (fun z i => ∑ j, if z = e j then 0 else P i j ^ 2)
private theorem offBlock_sq_le_commutator_sq (e : Fin n → ℝ) (P : Weight n n) {γ : ℝ}
    (hγ : 0 < γ) (hgap : ∀ i j, e i ≠ e j → γ ≤ |e i - e j|) :
    γ ^ 2 * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2) ≤
      ∑ i, ∑ j, ((Matrix.diagonal e * P - P * Matrix.diagonal e) i j) ^ 2 := by
  classical
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (P i j) (e j),
    ← sub_mul, mul_pow]
  by_cases hij : e i = e j
  · rw [if_pos hij, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [if_neg hij]
    have hsq : γ ^ 2 ≤ (e i - e j) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hγ.le (hgap i j hij) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
theorem eventually_trace_diag_gap_le_commutator (e : Fin n → ℝ) {b γ : ℝ}
    (hb : 0 ≤ b) (hcap : ∀ i, |e i| ≤ b) (hγ : 0 < γ)
    (hgap : ∀ i j, e i ≠ e j → γ ≤ |e i - e j|)
    {P₀ : Weight n n} (hP₀s : P₀.IsSymm) (hP₀i : P₀ * P₀ = P₀)
    (hP₀c : Matrix.diagonal e * P₀ = P₀ * Matrix.diagonal e) :
    ∀ᶠ P in 𝓝 P₀, P.IsSymm → P * P = P →
      |Matrix.trace (Matrix.diagonal e * P) - Matrix.trace (Matrix.diagonal e * P₀)| ≤
        (2 * b / γ ^ 2) * ∑ i, ∑ j, ((Matrix.diagonal e * P - P * Matrix.diagonal e) i j) ^ 2 := by
  classical
  let values := Finset.univ.image e
  let B := eigBlock e
  have hClose : ∀ᶠ P in 𝓝 P₀, ∀ z ∈ values,
      |Matrix.trace (B z P) - Matrix.trace (B z P₀)| < 1 / 4 ∧
      2 * Matrix.trace (B z P - B z P * B z P) < 1 / 4 := by
    refine (Finset.eventually_all values).2 fun z _ => ?_
    have hBlock : Continuous (B z) := continuous_id.matrix_submatrix Subtype.val Subtype.val
    have hBlockTr := hBlock.matrix_trace
    have hTraceLim : Tendsto (fun P => |Matrix.trace (B z P) - Matrix.trace (B z P₀)|) (𝓝 P₀) (𝓝 0) := by
      have h := (hBlockTr.tendsto P₀).sub_const (Matrix.trace (B z P₀))
      simpa only [sub_self, abs_zero] using h.abs
    have hDef : Continuous (fun P => 2 * Matrix.trace (B z P - B z P * B z P)) :=
      continuous_const.mul ((hBlock.sub (hBlock.mul hBlock)).matrix_trace)
    have hDefLim : Tendsto (fun P => 2 * Matrix.trace (B z P - B z P * B z P)) (𝓝 P₀) (𝓝 0) := by
      simpa only [B, eigBlock_projector_of_commutes hP₀i e hP₀c z, sub_self, Matrix.trace_zero, mul_zero]
        using hDef.tendsto P₀
    exact ((tendsto_order.1 hTraceLim).2 (1 / 4) (by norm_num)).and
      ((tendsto_order.1 hDefLim).2 (1 / 4) (by norm_num))
  filter_upwards [hClose] with P hnear hPs hPi
  have hGap (z : ℝ) (hz : z ∈ values) :
      |Matrix.trace (B z P) - Matrix.trace (B z P₀)| ≤ 2 * Matrix.trace (B z P - B z P * B z P) := by
    obtain ⟨hM, hMc⟩ := eigBlock_projector_psd hPs hPi e z
    obtain ⟨hPb, hPbc⟩ := eigBlock_projector_psd hP₀s hP₀i e z
    exact abs_trace_gap_le_trace_defect hM hMc hPb hPbc
      (eigBlock_projector_of_commutes hP₀i e hP₀c z) (hnear z hz).1 (hnear z hz).2
  have hWeighted (z : ℝ) (hz : z ∈ values) :
      |z * (Matrix.trace (B z P) - Matrix.trace (B z P₀))| ≤
        (2 * b) * Matrix.trace (B z P - B z P * B z P) := by
    rw [abs_mul]
    obtain ⟨i, _, hEq⟩ := Finset.mem_image.1 hz
    have hzcap : |z| ≤ b := hEq ▸ hcap i
    calc
      _ ≤ |z| * (2 * Matrix.trace (B z P - B z P * B z P)) :=
        mul_le_mul_of_nonneg_left (hGap z hz) (abs_nonneg _)
      _ ≤ b * (2 * Matrix.trace (B z P - B z P * B z P)) :=
        mul_le_mul_of_nonneg_right hzcap ((abs_nonneg _).trans (hGap z hz))
      _ = _ := by ring
  rw [trace_diagonal_mul_eq_sum_blocks, trace_diagonal_mul_eq_sum_blocks, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hγsq : γ ^ 2 ≠ 0 := pow_ne_zero _ hγ.ne'
  calc
    _ ≤ ∑ z ∈ values, |z * (Matrix.trace (B z P) - Matrix.trace (B z P₀))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ values, (2 * b) * Matrix.trace (B z P - B z P * B z P) :=
      Finset.sum_le_sum hWeighted
    _ = (2 * b) * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x : ℝ => (2 * b) * x) (trace_block_defects_eq_offBlock e hPs hPi)
    _ = (2 * b / γ ^ 2) * (γ ^ 2 * (∑ i, ∑ j, if e i = e j then 0 else P i j ^ 2)) := by
      field_simp [hγsq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (offBlock_sq_le_commutator_sq e P hγ hgap) (by positivity)
private theorem exists_eigenvalue_gap (e : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i j, e i ≠ e j → γ ≤ |e i - e j| := by
  classical
  let f (p : Fin n × Fin n) := |e p.1 - e p.2|
  let indices := Finset.univ.filter fun p : Fin n × Fin n => e p.1 ≠ e p.2
  by_cases hh : indices.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image indices f hh
    refine ⟨f p, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.1 hp).2), ?_⟩
    intro i j hij
    exact hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  · refine ⟨1, zero_lt_one, fun i j hij => False.elim (hh ?_)⟩
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
private theorem trace_gram_eq_sum_squares (X : Weight k n) :
    Matrix.trace (X * Xᵀ) = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
private theorem sum_squares_orthogonal_conjugation (U : Weight n n) (hU : U * Uᵀ = 1)
    (X : Weight n n) :
    (∑ i, ∑ j, ((Uᵀ * X * U) i j) ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  rw [← trace_gram_eq_sum_squares, ← trace_gram_eq_sum_squares,
    Matrix.transpose_mul (Uᵀ * X) U, Matrix.transpose_mul Uᵀ X, Matrix.transpose_transpose]
  have hEq : Uᵀ * X * U * (Uᵀ * (Xᵀ * U)) = Uᵀ * X * (U * Uᵀ) * Xᵀ * U := by
    simp only [Matrix.mul_assoc]
  rw [hEq, hU, Matrix.mul_one, Matrix.mul_assoc Uᵀ X Xᵀ, Matrix.trace_mul_cycle,
    hU, Matrix.one_mul]
theorem eventually_trace_gap_le_commutator {A P₀ : Weight n n} (hA : A.IsSymm)
    (hP₀s : P₀.IsSymm) (hP₀i : P₀ * P₀ = P₀) (hP₀c : A * P₀ = P₀ * A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in 𝓝 P₀, P.IsSymm → P * P = P →
      |Matrix.trace (A * P) - Matrix.trace (A * P₀)| ≤
        C * ∑ i, ∑ j, ((A * P - P * A) i j) ^ 2 := by
  classical
  have hAh : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let U : Weight n n := hAh.eigenvectorUnitary
  let e := hAh.eigenvalues
  let D := Matrix.diagonal e
  let compressA (P : Weight n n) := Uᵀ * P * U
  let b := ∑ i, |e i|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcap (i : Fin n) : |e i| ≤ b := Finset.single_le_sum (fun j _ => abs_nonneg (e j)) (Finset.mem_univ i)
  obtain ⟨γ, hγ, hgap⟩ := exists_eigenvalue_gap e
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_mul_star_self hAh.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      using unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hSpec : A = U * D * Uᵀ := by
    simpa only [U, D, e, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hAh.spectral_theorem
  have hLeft (P : Weight n n) : D * compressA P = compressA (A * P) := by
    have hE : D * Uᵀ = Uᵀ * A := by
      rw [hSpec, ← Matrix.mul_assoc Uᵀ (U * D) Uᵀ, ← Matrix.mul_assoc Uᵀ U D, hUtU, Matrix.one_mul]
    simp only [compressA, ← Matrix.mul_assoc, hE]
  have hRight (P : Weight n n) : compressA P * D = compressA (P * A) := by
    have hE : U * D = A * U := by
      rw [hSpec, Matrix.mul_assoc (U * D) Uᵀ U, hUtU, Matrix.mul_one]
    simp only [compressA, Matrix.mul_assoc, hE]
  have hCom (P : Weight n n) : D * compressA P - compressA P * D = compressA (A * P - P * A) := by
    rw [hLeft, hRight]
    simp only [compressA, Matrix.mul_sub, Matrix.sub_mul]
  have hTr (P : Weight n n) : Matrix.trace (D * compressA P) = Matrix.trace (A * P) := by
    rw [hLeft]
    change Matrix.trace (Uᵀ * (A * P) * U) = Matrix.trace (A * P)
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hSym {P : Weight n n} (hp : P.IsSymm) : (compressA P).IsSymm := by
    simp only [Matrix.IsSymm, compressA, Matrix.transpose_mul, Matrix.transpose_transpose,
      hp.eq, Matrix.mul_assoc]
  have hIdem {P : Weight n n} (hp : P * P = P) : compressA P * compressA P = compressA P := by
    have hEq : Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * (U * Uᵀ) * P * U := by
      simp only [Matrix.mul_assoc]
    change Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * U
    rw [hEq, hUU, Matrix.mul_one, Matrix.mul_assoc Uᵀ P P, hp]
  have hComm₀ : D * compressA P₀ = compressA P₀ * D := by rw [hLeft, hRight, hP₀c]
  have hCont : Continuous compressA := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ⟨2 * b / γ ^ 2, by positivity, ?_⟩
  have hev := (hCont.tendsto P₀).eventually
    (eventually_trace_diag_gap_le_commutator e hb hcap hγ hgap (hSym hP₀s) (hIdem hP₀i) hComm₀)
  filter_upwards [hev] with P h hp hi
  have hFinal := h (hSym hp) (hIdem hi)
  change |Matrix.trace (D * compressA P) - Matrix.trace (D * compressA P₀)| ≤
    (2 * b / γ ^ 2) * ∑ i, ∑ j, ((D * compressA P - compressA P * D) i j) ^ 2 at hFinal
  simpa only [hTr, hCom, compressA, sum_squares_orthogonal_conjugation U hUU] using hFinal
private theorem trace_nonneg_of_posSemidef {M : Weight n n} (hM : M.PosSemidef) :
    0 ≤ Matrix.trace M := by
  apply Finset.sum_nonneg
  intro i _
  simpa only [Matrix.diag_apply, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.transpose_apply] using hM.2 (Pi.single i 1)
private def frobeniusSq (X : Weight k n) : ℝ := ∑ i, ∑ j, X i j ^ 2
private theorem frobeniusSq_nonneg (X : Weight k n) : 0 ≤ frobeniusSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
private theorem frobeniusSq_mul_le {m : ℕ} (X : Weight k n) (Y : Weight n m) :
    frobeniusSq (X * Y) ≤ frobeniusSq X * frobeniusSq Y := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ l, (X i l) ^ 2) * (∑ l, (Y l j) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => X i l) (fun l => Y l j)
    _ = _ := by
      simp only [← Finset.mul_sum, frobeniusSq]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
private theorem frame_projection_symm (Q : Weight k n) : (Qᵀ * Q).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
private theorem frame_projection_idem (Q : Weight k n) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * Q := by
  rw [← Matrix.mul_assoc (Qᵀ * Q) Qᵀ Q, Matrix.mul_assoc Qᵀ Q Qᵀ, hQ, Matrix.mul_one]
private theorem projector_right_cross_sq {A : Weight n n} (hA : A.IsSymm) (Q : Weight k n)
    (hQ : Q * Qᵀ = 1) :
    let P := Qᵀ * Q
    frobeniusSq (A * P - P * A) = 2 * frobeniusSq (Q * A * (1 - P)) := by
  let P := Qᵀ * Q
  let Z := P * A * (1 - P)
  let X := Q * A * (1 - P)
  have hP : Pᵀ = P := (frame_projection_symm Q).eq
  have hPi : P * P = P := frame_projection_idem Q hQ
  have hPC : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
  have hZt : Zᵀ = (1 - P) * A * P := by
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP, hA.eq,
      Matrix.mul_assoc]
  have hComm : A * P - P * A = Zᵀ - Z := by
    rw [hZt]
    dsimp only [Z]
    noncomm_ring
  have hZZ : Z * Z = 0 := by
    have he : Z * Z = P * A * ((1 - P) * P) * A * (1 - P) := by
      simp only [Z, Matrix.mul_assoc]
    rw [he, hPC, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hZtZt : Zᵀ * Zᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using congrArg Matrix.transpose hZZ
  have hCross : Z = Qᵀ * X := by simp only [X, Z, P, Matrix.mul_assoc]
  change frobeniusSq (A * P - P * A) = 2 * frobeniusSq X
  calc
    _ = 2 * frobeniusSq Z := by
      rw [hComm]
      simp only [frobeniusSq, ← trace_gram_eq_sum_squares, Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, hZZ, hZtZt, Matrix.trace_sub,
        Matrix.trace_zero, Matrix.trace_add, sub_zero, zero_sub, sub_neg_eq_add, two_mul]
      rw [Matrix.trace_mul_comm Zᵀ Z]
    _ = _ := by
      have hIsom : (Qᵀ * X) * (Qᵀ * X)ᵀ = Qᵀ * (X * Xᵀ) * Q := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      simp only [frobeniusSq, ← trace_gram_eq_sum_squares, hCross, hIsom, Matrix.trace_mul_cycle,
        hQ, Matrix.one_mul]
private theorem frame_projection_commutes_of_cross_zero {A : Weight n n} (hA : A.IsSymm)
    (Q : Weight k n) (hZ : Q * A * (1 - Qᵀ * Q) = 0) : A * (Qᵀ * Q) = (Qᵀ * Q) * A := by
  let P := Qᵀ * Q
  have h₁ : P * A * (1 - P) = 0 := by
    have he : P * A * (1 - P) = Qᵀ * (Q * A * (1 - P)) := by
      simp only [P, Matrix.mul_assoc]
    rw [he, hZ, Matrix.mul_zero]
  have h₂ : (1 - P) * A * P = 0 := by
    have hP : Pᵀ = P := (frame_projection_symm Q).eq
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_zero, hP, hA.eq, Matrix.mul_assoc] using
      congrArg Matrix.transpose h₁
  apply sub_eq_zero.mp
  change A * P - P * A = 0
  calc
    _ = (1 - P) * A * P - P * A * (1 - P) := by noncomm_ring
    _ = _ := by rw [h₁, h₂, sub_self]
private theorem projector_complement_sq_le (Q : Weight k n) (hQ : Q * Qᵀ = 1) :
    frobeniusSq (1 - Qᵀ * Q) ≤ (n : ℝ) := by
  let P := Qᵀ * Q
  have hSym : P.IsSymm := frame_projection_symm Q
  have hId : P * P = P := frame_projection_idem Q hQ
  have hs : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hId]
    abel
  change frobeniusSq (1 - P) ≤ _
  simp only [frobeniusSq, ← trace_gram_eq_sum_squares, Matrix.transpose_sub,
    Matrix.transpose_one, hSym.eq, hs, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    sub_le_self_iff]
  exact trace_nonneg_of_posSemidef (posSemidef_of_symmetric_idempotent hSym hId)
private theorem endpoint_commutator_le_residual {A : Weight n n} (hA : A.PosDef) (Y Q : Weight k n)
    (hQ : Q * Qᵀ = 1) (hSupport : Y * (Qᵀ * Q) = Y) :
    let P := Qᵀ * Q
    frobeniusSq (A * P - P * A) ≤ (2 * frobeniusSq A * n) * frobeniusSq (Y * A⁻¹ - Q) := by
  let P := Qᵀ * Q
  let L := Y * A⁻¹ - Q
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hL : Q * A * (1 - P) = -(L * A * (1 - P)) := by
    have hY : Y * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hSupport, sub_self]
    simp only [L, Matrix.sub_mul, Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit,
      hY, zero_sub, neg_neg]
  have hneg (X : Weight k n) : frobeniusSq (-X) = frobeniusSq X := by
    simp only [frobeniusSq, Matrix.neg_apply, neg_sq]
  change frobeniusSq (A * P - P * A) ≤ _ * frobeniusSq L
  rw [projector_right_cross_sq hAs Q hQ]
  change 2 * frobeniusSq (Q * A * (1 - P)) ≤ _
  rw [hL, hneg]
  have hbound := frobeniusSq_mul_le (L * A) (1 - P)
  have hfirst := frobeniusSq_mul_le L A
  have hnext := mul_le_mul hfirst (projector_complement_sq_le Q hQ)
    (frobeniusSq_nonneg _) (mul_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _))
  calc
    _ ≤ 2 * (frobeniusSq (L * A) * frobeniusSq (1 - P)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ 2 * ((frobeniusSq L * frobeniusSq A) * n) := mul_le_mul_of_nonneg_left hnext (by norm_num)
    _ = _ := by ring
theorem eventually_endpoint_energy_gap_le_residual {A : Weight n n} (hA : A.PosDef)
    {Q₀ : Weight k n} (hQ₀ : Q₀ * Q₀ᵀ = 1) (hZ₀ : Q₀ * A * (1 - Q₀ᵀ * Q₀) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q in 𝓝 Q₀, ∀ (Y : Weight k n) (R : Weight k k),
      Q * Qᵀ = 1 → Y * Qᵀ = R → Y * (Qᵀ * Q) = Y →
      |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤
      C * ∑ i, ∑ j, (Y * A⁻¹ - Q) i j ^ 2 := by
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  obtain ⟨C, hC, hev⟩ := eventually_trace_gap_le_commutator hAs
    (frame_projection_symm Q₀) (frame_projection_idem Q₀ hQ₀)
    (frame_projection_commutes_of_cross_zero hAs Q₀ hZ₀)
  have hProj : Continuous (fun Q : Weight k n => Qᵀ * Q) := continuous_id.matrix_transpose.matrix_mul continuous_id
  have hNear := (hProj.tendsto Q₀).eventually hev
  obtain ⟨Aroot, hRoot⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA.posSemidef
  let b := frobeniusSq Aroot
  have hAcap : (b • (1 : Weight n n) - A).PosSemidef := by
    simpa only [b, frobeniusSq, hRoot, Matrix.conjTranspose_eq_transpose_of_trivial] using gram_le_frobenius_sq Aroot
  let c := 2 * frobeniusSq A * n
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg (by norm_num) (frobeniusSq_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨(b + C * c) / 2, div_nonneg (add_nonneg (frobeniusSq_nonneg _) (mul_nonneg hC hc)) (by norm_num), ?_⟩
  filter_upwards [hNear] with Q h Y R hQ hYQ hSupport
  let P := Qᵀ * Q
  let L := Y * A⁻¹ - Q
  have hGap : |Matrix.trace (A * P) - Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ C * (c * frobeniusSq L) := by
    exact (h (frame_projection_symm Q) (frame_projection_idem Q hQ)).trans
      (mul_le_mul_of_nonneg_left (endpoint_commutator_le_residual hA Y Q hQ hSupport) hC)
  have hTrace : Matrix.trace (L * A * Lᵀ) ≤ b * frobeniusSq L := by
    have hB := trace_nonneg_of_posSemidef (hAcap.mul_mul_conjTranspose_same L)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg, trace_gram_eq_sum_squares, frobeniusSq] using hB
  have hTrNonneg : 0 ≤ Matrix.trace (L * A * Lᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_nonneg_of_posSemidef (hA.posSemidef.mul_mul_conjTranspose_same L)
  rw [endpoint_potential_square hA Y Q hYQ]
  change |(1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) - (1 / 2 : ℝ) * Matrix.trace (A * P) +
    (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ ((b + C * c) / 2) * frobeniusSq L
  have he : (1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) - (1 / 2 : ℝ) * Matrix.trace (A * P) +
      (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀)) =
      (1 / 2 : ℝ) * Matrix.trace (L * A * Lᵀ) -
      (1 / 2 : ℝ) * (Matrix.trace (A * P) - Matrix.trace (A * (Q₀ᵀ * Q₀))) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hTrNonneg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [hTrace, hGap]
private theorem frobeniusSq_neg (X : Weight k n) : frobeniusSq (-X) = frobeniusSq X := by
  simp only [frobeniusSq, Matrix.neg_apply, neg_sq]
private theorem frobeniusSq_smul (c : ℝ) (X : Weight k n) :
    frobeniusSq (c • X) = c ^ 2 * frobeniusSq X := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
private theorem frobeniusSq_add_le (X Y : Weight k n) :
    frobeniusSq (X + Y) ≤ 2 * (frobeniusSq X + frobeniusSq Y) := by
  unfold frobeniusSq
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.add_apply]
  nlinarith only [sq_nonneg (X i j - Y i j)]
private theorem trace_sq_le_frobeniusSq (M : Weight k k) :
    Matrix.trace M ^ 2 ≤ (k : ℝ) * frobeniusSq M := by
  have hs : (∑ i, M i i ^ 2) ≤ frobeniusSq M := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ i)
  calc
    _ ≤ (k : ℝ) * ∑ i, M i i ^ 2 := by
      simpa only [Matrix.trace, Matrix.diag_apply, one_mul, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) (fun i => M i i)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
private theorem trace_weighted_average_gap {R N S : Weight k k} (hR : R.PosSemidef)
    (hN : N.IsSymm) (hS : S.IsSymm) {q c : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ 1 - q) (hc : 0 < c)
    (hNlow : (N - c • (1 : Weight k k)).PosSemidef)
    (hSlow : (S - c • (1 : Weight k k)).PosSemidef)
    (hSquare : R * R = q • (N * N) + (1 - q) • (S * S)) :
    |Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤
      (1 + (k : ℝ) * (q * (1 - q)) ^ 2 / c ^ 2) * frobeniusSq (N - S) := by
  let L := q • N + (1 - q) • S
  let D := frobeniusSq (N - S)
  let C := ((k : ℝ) * (q * (1 - q)) ^ 2) / c ^ 2
  have hL : L.IsSymm := (hN.smul _).add (hS.smul _)
  have hLf : (L - c • (1 : Weight k k)).PosSemidef := by
    have hp := (psd_scale hNlow hq).add (psd_scale hSlow hε)
    have hE : q • (N - c • (1 : Weight k k)) + (1 - q) • (S - c • 1) = L - c • 1 := by
      dsimp [L]
      module
    rwa [hE] at hp
  have hSq : R * R - L * L = (q * (1 - q)) • ((N - S) * (N - S)) := by
    rw [hSquare]
    exact square_weighted_mean_defect q N S
  have hSyl : frobeniusSq (R - L) ≤ frobeniusSq (R * R - L * L) / c ^ 2 :=
    sylvester_gap_frobenius_sq hL hR hc hLf
  rw [hSq, frobeniusSq_smul] at hSyl
  have hFrob : frobeniusSq (R - L) ≤ ((q * (1 - q)) ^ 2 * D ^ 2) / c ^ 2 := by
    apply hSyl.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [D, pow_two] using mul_le_mul_of_nonneg_left
      (frobeniusSq_mul_le (N - S) (N - S)) (sq_nonneg (q * (1 - q)))
  have hTrace : Matrix.trace (R - L) ^ 2 ≤ C * D ^ 2 := by
    calc
      _ ≤ (k : ℝ) * frobeniusSq (R - L) := trace_sq_le_frobeniusSq _
      _ ≤ (k : ℝ) * ((q * (1 - q)) ^ 2 * D ^ 2 / c ^ 2) :=
        mul_le_mul_of_nonneg_left hFrob (Nat.cast_nonneg _)
      _ = _ := by dsimp [C]; ring
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC2 : C ≤ (1 + C) ^ 2 := by nlinarith only [hC, sq_nonneg C]
  have hAbs : |Matrix.trace (R - L)| ≤ (1 + C) * D := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (by positivity) (frobeniusSq_nonneg _))
    rw [mul_pow]
    exact hTrace.trans (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
  have hEq := Matrix.trace_sub R L
  simp only [L, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hEq
  have he : Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S = Matrix.trace (R - L) :=
    by linarith only [hEq]
  simpa only [he, C, D] using hAbs
private theorem frobeniusSq_three_mul_le {m p : ℕ} (X : Weight k n) (Y : Weight n m)
    (Z : Weight m p) : frobeniusSq (X * Y * Z) ≤ frobeniusSq X * frobeniusSq Y * frobeniusSq Z :=
  (frobeniusSq_mul_le (X * Y) Z).trans
    (mul_le_mul_of_nonneg_right (frobeniusSq_mul_le X Y) (frobeniusSq_nonneg Z))
private theorem inverse_sub_eq_sandwich {N S : Weight k k} (hN : N.PosDef) (hS : S.PosDef) :
    N⁻¹ - S⁻¹ = N⁻¹ * (S - N) * S⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc N⁻¹ S S⁻¹,
    Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.mul_one,
    Matrix.nonsing_inv_mul N hN.det_pos.ne'.isUnit, Matrix.one_mul]
private theorem frobeniusSq_diff_le_inverse_diff {N S : Weight k k} (hN : N.PosDef) (hS : S.PosDef) :
    frobeniusSq (N - S) ≤ frobeniusSq N * frobeniusSq (N⁻¹ - S⁻¹) * frobeniusSq S := by
  have hE : N - S = N * (S⁻¹ - N⁻¹) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc N S⁻¹ S,
      Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit, Matrix.mul_one,
      Matrix.mul_nonsing_inv N hN.det_pos.ne'.isUnit, Matrix.one_mul]
  rw [hE]
  simpa only [← neg_sub N⁻¹ S⁻¹, frobeniusSq_neg] using frobeniusSq_three_mul_le N (S⁻¹ - N⁻¹) S
private theorem frobeniusSq_square_diff_le (N S : Weight k k) :
    frobeniusSq (S * S - N * N) ≤ 2 * (frobeniusSq S + frobeniusSq N) * frobeniusSq (N - S) := by
  have hE : S * S - N * N = S * (S - N) + (S - N) * N := by noncomm_ring
  rw [hE]
  calc
    _ ≤ 2 * (frobeniusSq (S * (S - N)) + frobeniusSq ((S - N) * N)) := frobeniusSq_add_le _ _
    _ ≤ 2 * (frobeniusSq S * frobeniusSq (S - N) + frobeniusSq (S - N) * frobeniusSq N) :=
      mul_le_mul_of_nonneg_left (add_le_add (frobeniusSq_mul_le _ _) (frobeniusSq_mul_le _ _)) (by norm_num)
    _ = _ := by rw [← neg_sub N S, frobeniusSq_neg]; ring
theorem strict_polar_error_bounds (A : Weight n n) {q c b : ℝ}
    (hq : 0 ≤ q) (hε : 0 ≤ 1 - q) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Weight k n) {R N S : Weight k k},
      R.PosDef → N.PosDef → S.PosDef →
      (N - c • (1 : Weight k k)).PosSemidef → (S - c • (1 : Weight k k)).PosSemidef →
      R * R = q • (N * N) + (1 - q) • (S * S) →
      (∑ i, ∑ j, N i j ^ 2) ≤ b → (∑ i, ∑ j, S i j ^ 2) ≤ b →
      (∑ i, ∑ j, N⁻¹ i j ^ 2) ≤ b → (∑ i, ∑ j, R⁻¹ i j ^ 2) ≤ b →
      (∑ i, ∑ j, Y i j ^ 2) ≤ b →
      (|Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤
        C * ∑ i, ∑ j, (N⁻¹ - S⁻¹) i j ^ 2) ∧
      (∑ i, ∑ j, (Y * A⁻¹ - R⁻¹ * Y) i j ^ 2) ≤
        C * ((∑ i, ∑ j, (Y * A⁻¹ - N⁻¹ * Y) i j ^ 2) + (∑ i, ∑ j, (N⁻¹ - S⁻¹) i j ^ 2)) := by
  let a₁ := 1 + (k : ℝ) * (q * (1 - q)) ^ 2 / c ^ 2
  let a₂ := (1 - q) ^ 2 * (4 * b) / c ^ 2
  let g := 2 * b ^ 3 * a₂ * b ^ 2
  let C := a₁ * b ^ 2 + (2 + g)
  have h₁ : 0 ≤ a₁ := by dsimp only [a₁]; positivity
  have h₂ : 0 ≤ a₂ := by dsimp only [a₂]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Y R N S hR hN hS hNlow hSlow hSquare hNb hSb hNinvb hRinvb hYb
  change frobeniusSq N ≤ b at hNb
  change frobeniusSq S ≤ b at hSb
  let j := frobeniusSq (N⁻¹ - S⁻¹)
  let d := frobeniusSq (N - S)
  let x := frobeniusSq (Y * A⁻¹ - N⁻¹ * Y)
  have hj : 0 ≤ j := frobeniusSq_nonneg _
  have hx : 0 ≤ x := frobeniusSq_nonneg _
  have hNs : N.IsSymm := by simpa using hN.isHermitian.eq
  have hSs : S.IsSymm := by simpa using hS.isHermitian.eq
  have hD : d ≤ b ^ 2 * j := by
    calc
      d ≤ frobeniusSq N * j * frobeniusSq S := frobeniusSq_diff_le_inverse_diff hN hS
      _ ≤ b * j * b :=
        mul_le_mul (mul_le_mul_of_nonneg_right hNb hj) hSb (frobeniusSq_nonneg _) (mul_nonneg hb hj)
      _ = _ := by ring
  constructor
  · change _ ≤ C * j
    have hGap := trace_weighted_average_gap hR.posSemidef hNs hSs hq hε hc hNlow hSlow hSquare
    calc
      _ ≤ a₁ * d := hGap
      _ ≤ a₁ * (b ^ 2 * j) := mul_le_mul_of_nonneg_left hD h₁
      _ = (a₁ * b ^ 2) * j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2 + g)) hj
  · change frobeniusSq (Y * A⁻¹ - R⁻¹ * Y) ≤ C * (x + j)
    have hRN : frobeniusSq (R - N) ≤ a₂ * d := by
      have hDiff : R * R - N * N = (1 - q) • (S * S - N * N) := by rw [hSquare]; module
      have hSyl : frobeniusSq (R - N) ≤ frobeniusSq (R * R - N * N) / c ^ 2 :=
        sylvester_gap_frobenius_sq hNs hR.posSemidef hc hNlow
      have hSd : frobeniusSq (S * S - N * N) ≤ (4 * b) * d := by
        apply (frobeniusSq_square_diff_le N S).trans
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hNb, hSb]) (frobeniusSq_nonneg _)
      rw [hDiff, frobeniusSq_smul] at hSyl
      calc
        _ ≤ (1 - q) ^ 2 * frobeniusSq (S * S - N * N) / c ^ 2 := hSyl
        _ ≤ (1 - q) ^ 2 * ((4 * b) * d) / c ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSd (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by dsimp only [a₂]; ring
    have hInvDiff : frobeniusSq ((N⁻¹ - R⁻¹) * Y) ≤ b ^ 3 * (a₂ * (b ^ 2 * j)) := by
      rw [inverse_sub_eq_sandwich hN hR]
      calc
        _ ≤ (frobeniusSq N⁻¹ * frobeniusSq (R - N) * frobeniusSq R⁻¹) * frobeniusSq Y :=
          (frobeniusSq_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (frobeniusSq_three_mul_le _ _ _) (frobeniusSq_nonneg _))
        _ ≤ (b * (a₂ * (b ^ 2 * j)) * b) * b := by
          have hRd := hRN.trans (mul_le_mul_of_nonneg_left hD h₂)
          have hNM := mul_le_mul hNinvb hRd (frobeniusSq_nonneg _) hb
          have hNR := mul_le_mul hNM hRinvb (frobeniusSq_nonneg _) (by positivity)
          exact mul_le_mul hNR hYb (frobeniusSq_nonneg _) (by positivity)
        _ = _ := by ring
    have hEq : Y * A⁻¹ - R⁻¹ * Y = (Y * A⁻¹ - N⁻¹ * Y) + (N⁻¹ - R⁻¹) * Y := by
      rw [Matrix.sub_mul]
      abel
    rw [hEq]
    have htwoC : 2 ≤ C := by dsimp only [C]; linarith only [hg, mul_nonneg h₁ (sq_nonneg b)]
    have hgC : g ≤ C := by dsimp only [C]; linarith only [mul_nonneg h₁ (sq_nonneg b)]
    calc
      _ ≤ 2 * (x + frobeniusSq ((N⁻¹ - R⁻¹) * Y)) := frobeniusSq_add_le _ _
      _ ≤ 2 * (x + b ^ 3 * (a₂ * (b ^ 2 * j))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hInvDiff x) (by norm_num)
      _ = 2 * x + g * j := by dsimp only [g]; ring
      _ ≤ C * x + C * j := add_le_add (mul_le_mul_of_nonneg_right htwoC hx)
        (mul_le_mul_of_nonneg_right hgC hj)
      _ = _ := by rw [mul_add]
theorem eventually_strict_energy_gap_le_residual {A : Weight n n} (hA : A.PosDef)
    {Q₀ : Weight k n} (hQ₀ : Q₀ * Q₀ᵀ = 1) (hZ₀ : Q₀ * A * (1 - Q₀ᵀ * Q₀) = 0)
    {q c b : ℝ} (hq : 0 ≤ q) (hε : 0 < 1 - q) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q in 𝓝 Q₀, ∀ (Y : Weight k n) {R N S : Weight k k},
      R.PosDef → N.PosDef → S.PosDef → Q = R⁻¹ * Y → Y * Yᵀ = R * R →
      (N - c • (1 : Weight k k)).PosSemidef → (S - c • (1 : Weight k k)).PosSemidef →
      R * R = q • (N * N) + (1 - q) • (S * S) →
      (∑ i, ∑ j, N i j ^ 2) ≤ b → (∑ i, ∑ j, S i j ^ 2) ≤ b →
      (∑ i, ∑ j, N⁻¹ i j ^ 2) ≤ b → (∑ i, ∑ j, R⁻¹ i j ^ 2) ≤ b →
      (∑ i, ∑ j, Y i j ^ 2) ≤ b →
      |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - q * Matrix.trace N -
        (1 - q) * Matrix.trace S + (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤
      C * ((∑ i, ∑ j, (Y * A⁻¹ - N⁻¹ * Y) i j ^ 2) +
        (∑ i, ∑ j, (((1 - q) / 2) • (N⁻¹ - S⁻¹)) i j ^ 2)) := by
  obtain ⟨C₁, hC₁, hNear⟩ := eventually_endpoint_energy_gap_le_residual hA hQ₀ hZ₀
  obtain ⟨C₂, hC₂, hPolar⟩ := strict_polar_error_bounds (k := k) A hq hε.le hc hb
  let cε := (2 / (1 - q)) ^ 2
  let C₃ := C₁ * C₂ + C₂
  have hcε : 0 ≤ cε := sq_nonneg _
  have hC₃ : 0 ≤ C₃ := add_nonneg (mul_nonneg hC₁ hC₂) hC₂
  refine ⟨C₃ * (1 + cε), mul_nonneg hC₃ (by positivity), ?_⟩
  filter_upwards [hNear] with Q hQ Y R N S hR hN hS hQeq hYY hNlo hSlo hSquare hNb hSb hNinvb hRinvb hYb
  have hGram : Q * Qᵀ = 1 ∧ Y * Qᵀ = R := by
    rw [hQeq]
    exact polar_rectangular_gram hR Y hYY
  have hYeq : R * Q = Y := by rw [hQeq, Matrix.mul_nonsing_inv_cancel_left R Y hR.det_pos.ne'.isUnit]
  have hSupport : Y * (Qᵀ * Q) = Y := by rw [← Matrix.mul_assoc, hGram.2, hYeq]
  have hEnd := hQ Y R hGram.1 hGram.2 hSupport
  let J := ((1 - q) / 2) • (N⁻¹ - S⁻¹)
  let gY := frobeniusSq (Y * A⁻¹ - N⁻¹ * Y)
  let gT := frobeniusSq J
  let j := frobeniusSq (N⁻¹ - S⁻¹)
  have hgY : 0 ≤ gY := frobeniusSq_nonneg _
  have hgT : 0 ≤ gT := frobeniusSq_nonneg _
  have hj : 0 ≤ j := frobeniusSq_nonneg _
  have hScale : j = cε * gT := by
    have hEq : gT = ((1 - q) / 2) ^ 2 * j := frobeniusSq_smul _ _
    have hCoef : cε * ((1 - q) / 2) ^ 2 = 1 := by
      dsimp only [cε]
      field_simp [hε.ne']
    rw [hEq, ← mul_assoc, hCoef, one_mul]
  obtain ⟨hgap, hgrad⟩ := hPolar Y hR hN hS hNlo hSlo hSquare hNb hSb hNinvb hRinvb hYb
  change frobeniusSq (Y * A⁻¹ - R⁻¹ * Y) ≤ C₂ * (gY + j) at hgrad
  have hGrad : frobeniusSq (Y * A⁻¹ - Q) ≤ C₂ * (gY + j) := by rwa [hQeq]
  have hBase : |(1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))| ≤ (C₁ * C₂) * (gY + j) :=
    hEnd.trans ((mul_le_mul_of_nonneg_left hGrad hC₁).trans_eq (by ring))
  have hErr : |Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S| ≤ C₂ * j := hgap
  have he : (1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - q * Matrix.trace N -
        (1 - q) * Matrix.trace S + (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀)) =
      ((1 / 2 : ℝ) * Matrix.trace (Y * A⁻¹ * Yᵀ) - Matrix.trace R +
        (1 / 2 : ℝ) * Matrix.trace (A * (Q₀ᵀ * Q₀))) +
      (Matrix.trace R - q * Matrix.trace N - (1 - q) * Matrix.trace S) := by ring
  rw [he]
  change _ ≤ C₃ * (1 + cε) * (gY + gT)
  refine (abs_add_le _ _).trans ((add_le_add hBase hErr).trans ?_)
  calc
    (C₁ * C₂) * (gY + j) + C₂ * j ≤ (C₁ * C₂) * (gY + j) + C₂ * (gY + j) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgY) hC₂) _
    _ = C₃ * (gY + j) := by dsimp only [C₃]; ring
    _ = C₃ * (gY + cε * gT) := by rw [hScale]
    _ ≤ C₃ * ((1 + cε) * (gY + gT)) := by
      apply mul_le_mul_of_nonneg_left _ hC₃
      nlinarith only [mul_nonneg hcε hgY, hgT]
    _ = _ := by ring
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
private noncomputable def psdRootOrZero (B : Weight r r) : Weight r r := by
  classical
  exact if h : B.PosSemidef then h.sqrt else 0
noncomputable def idealSlowLateral (τ : ℝ) (X : Weight r n) (T : Weight r r) : Weight r r :=
  psdRootOrZero ((2 * τ)⁻¹ • (X * Xᵀ - (1 - 2 * τ) • T))
noncomputable def idealSlowFeedforward (A : Weight n n) (X : Weight r n) (N : Weight r r) : Weight r n :=
  (2 : ℝ) • (N⁻¹ * X * A - X)
noncomputable def slowFeedforwardError (A : Weight n n) (X F : Weight r n) (N : Weight r r) : Weight r n :=
  (2 : ℝ) • ((F - N⁻¹ * X) * A)
theorem idealSlowLateral_eq_compressedGramRoot {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    idealSlowLateral τ (Vᵀ * W) (compress V (normalizedDefect τ W M)) = compressedGramRoot V M := by
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  have hq : 2 * τ ≠ 0 := by positivity
  have hsquare := compressedGramRoot_sq_in_coordinates hε V W hM
  dsimp only at hsquare
  unfold idealSlowLateral
  rw [← hsquare, smul_smul, inv_mul_cancel₀ hq, one_smul, (compressedGramRoot_spec V hM).2]
  rfl
private theorem hasDerivWithinAt_const_left_matrix_mul {a b c : ℕ}
    (L : Weight a b) {X : ℝ → Weight b c} {X' : Weight b c} {s : Set ℝ} {t : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (L * X u) i j) ((L * X') i j) s t := by
  simpa only [Matrix.zero_mul, zero_add] using
    hasDerivWithinAt_matrix_mul_apply (X' := (0 : Weight a b))
      (fun a b => hasDerivWithinAt_const t s (L a b)) hd i j
private theorem hasDerivWithinAt_const_right_matrix_mul {a b c : ℕ}
    {X : ℝ → Weight a b} {X' : Weight a b} (R : Weight b c) {s : Set ℝ} {t : ℝ}
    (hd : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t) (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (X u * R) i j) ((X' * R) i j) s t := by
  simpa only [Matrix.mul_zero, add_zero] using
    hasDerivWithinAt_matrix_mul_apply (Y' := (0 : Weight b c)) hd
      (fun a b => hasDerivWithinAt_const t s (R a b)) i j
theorem IsSolution.hasDerivWithinAt_projected_feedforward {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (V : Weight k r) (N : Weight r r) {t : ℝ} (ht : 0 ≤ t) (i : Fin r) (j : Fin n) :
    let X := Vᵀ * W t
    let F := Vᵀ * filters (W t) (M t)
    HasDerivWithinAt (fun u => (Vᵀ * W u) i j)
      ((idealSlowFeedforward A X N + slowFeedforwardError A X F N) i j) (Ici 0) t := by
  dsimp only
  have he : Vᵀ * rhsW A (W t) (M t) =
      idealSlowFeedforward A (Vᵀ * W t) N + slowFeedforwardError A (Vᵀ * W t)
        (Vᵀ * filters (W t) (M t)) N := by
    simp only [rhsW, idealSlowFeedforward, slowFeedforwardError, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    module
  rw [← he]
  exact hasDerivWithinAt_const_left_matrix_mul Vᵀ (h t ht).2.1 i j
theorem IsSolution.hasDerivWithinAt_projected_normalizedDefect {τ : ℝ} (hτ : τ ≠ 0)
    (hε : 1 - 2 * τ ≠ 0) {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (V : Weight k r) {t : ℝ} (ht : 0 ≤ t) (i j : Fin r) :
    let T := compress V (normalizedDefect τ (W t) (M t))
    let N := compressedGramRoot V (M t)
    HasDerivWithinAt (fun u => compress V (normalizedDefect τ (W u) (M u)) i j)
      (((4 : ℝ) • (N * N - T)) i j) (Ici 0) t := by
  dsimp only
  rw [(compressedGramRoot_spec V (h t ht).1).2]
  have hd := hasDerivWithinAt_const_right_matrix_mul V
    (hasDerivWithinAt_const_left_matrix_mul Vᵀ (h.hasDerivWithinAt_normalizedDefect hτ hε hA ht)) i j
  simpa only [compress, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul] using hd
private theorem feedforwardError_entry_bound {A : Weight n n} {X F : Weight r n} {N : Weight r r}
    {B R e : ℝ} (hA : ∀ i j, |A i j| ≤ R)
    (hF : ∀ i j, |(F - N⁻¹ * X) i j| ≤ B * e) (i : Fin r) (j : Fin n) :
    |slowFeedforwardError A X F N i j| ≤ 2 * (n : ℝ) * (B * R) * e := by
  simp only [slowFeedforwardError, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  exact (mul_le_mul_of_nonneg_left (matrix_entry_abs_mul_le hF hA i j) (by norm_num)).trans_eq (by ring)
theorem IsSolution.eventually_slowDynamics {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let X := fun s => Vᵀ * W s
      let T := fun s => compress V (normalizedDefect τ (W s) (M s))
      let N := idealSlowLateral τ (X t) (T t)
      let E := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) N
      N.PosDef ∧
        (∀ i j, HasDerivWithinAt (fun s => X s i j) ((idealSlowFeedforward A (X t) N + E) i j) (Ici 0) t) ∧
        (∀ i j, HasDerivWithinAt (fun s => T s i j) (((4 : ℝ) • (N * N - T t)) i j) (Ici 0) t) ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) := by
  obtain ⟨B, hB, hErr⟩ := h.eventually_compressedGramRoot_filter_error hτ hhalf.le hκ hA hK hdom U V hU hV hKV hproj
  obtain ⟨R, hR, hAbound⟩ := fixed_matrix_entry_abs_bound A
  refine ⟨2 * (n : ℝ) * (B * R), by positivity, ?_⟩
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  filter_upwards [hErr, eventually_ge_atTop (0 : ℝ)] with t ht₀ ht
  dsimp only at ht₀ ⊢
  rw [idealSlowLateral_eq_compressedGramRoot hτ hhalf V (W t) (h t ht).1]
  exact ⟨ht₀.1, h.hasDerivWithinAt_projected_feedforward V _ ht,
    h.hasDerivWithinAt_projected_normalizedDefect hτ.ne' hε hAs V ht,
    feedforwardError_entry_bound hAbound ht₀.2⟩
theorem IsSolution.endpoint_defect_eq {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    {t : ℝ} (ht : 0 ≤ t) :
    defect (1 / 2) (W t) (M t) = Real.exp (-(4 * t)) • defect (1 / 2) (W 0) (M 0) := by
  ext i j
  let D := fun u => defect (1 / 2) (W u) (M u) i j
  let f := fun u => Real.exp (4 * u) * D u
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt D ((-4) * D u) (Ici 0) u := by
    have hx := h.hasDerivWithinAt_defect (by norm_num : (1 / 2 : ℝ) ≠ 0) hA hu i j
    simpa only [show 4 * (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_smul, add_zero,
      Matrix.smul_apply, smul_eq_mul, D] using hx
  have hf (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f 0 (Ici 0) u := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (Real.exp (4 * u) * 4) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul 4).exp
    convert he.hasDerivWithinAt.mul (hd u hu) using 1
    ring
  have hcont : ContinuousOn f (Ici 0) := fun u hu => (hf u hu).continuousWithinAt
  have hdi (u : ℝ) (hu : u ∈ interior (Ici (0 : ℝ))) :
      HasDerivWithinAt f 0 (interior (Ici (0 : ℝ))) u :=
    (hf u (interior_subset hu)).mono interior_subset
  have ha : AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    hcont hdi fun _ _ => le_rfl
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    hcont hdi fun _ _ => le_rfl
  have hf_eq : f t = f 0 := le_antisymm (ha left_mem_Ici ht ht) (hm left_mem_Ici ht ht)
  change Real.exp (4 * t) * D t = Real.exp (4 * 0) * D 0 at hf_eq
  rw [mul_zero, Real.exp_zero, one_mul] at hf_eq
  have hh := congrArg (fun x : ℝ => Real.exp (-(4 * t)) * x) hf_eq
  change Real.exp (-(4 * t)) * (Real.exp (4 * t) * D t) = Real.exp (-(4 * t)) * D 0 at hh
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
  exact hh
noncomputable def idealEndpointLateral (X : Weight r n) : Weight r r := psdRootOrZero (X * Xᵀ)
private theorem idealEndpointLateral_spec (X : Weight r n) :
    (idealEndpointLateral X).PosSemidef ∧
      idealEndpointLateral X * idealEndpointLateral X = X * Xᵀ := by
  have hp : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X
  rw [idealEndpointLateral, psdRootOrZero, dif_pos hp]
  exact ⟨hp.posSemidef_sqrt, by simpa only [pow_two] using hp.sq_sqrt⟩
private theorem endpoint_compressed_gram (V : Weight k r) (W : Weight k n) (M : Weight k k) :
    (Vᵀ * W) * (Vᵀ * W)ᵀ = compress V (M * M) + compress V (defect (1 / 2) W M) := by
  simp only [compress, defect, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel
private theorem filter_gap_from_square_gap {P N : Weight r r} (hPs : P.IsSymm) (hN : N.PosSemidef)
    {c e R B D : ℝ} (hc : 0 < c) (he : 0 ≤ e) (he' : e ≤ 1) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hfloor : (P - c • (1 : Weight r r)).PosSemidef)
    (hNfloor : (N * N - (c / 2) ^ 2 • (1 : Weight r r)).PosSemidef)
    {F X : Weight r n} (hF : ∀ i j, |F i j| ≤ R) (hres : ∀ i j, |(P * F - X) i j| ≤ B * e)
    (hgap : ∀ i j, |(N * N - P * P) i j| ≤ D * e ^ 2) :
    N.PosDef ∧ ∀ i j, |(F - N⁻¹ * X) i j| ≤
      (r : ℝ) * ((c / 2)⁻¹ * ((r : ℝ) * (((r : ℝ) * D / c) * R) + B)) * e := by
  have hN' := posDef_of_square_floor hN (half_pos hc) hNfloor
  let C := (r : ℝ) * D / c
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have heSq : e ^ 2 ≤ e := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he' he
  have hDiff (i j : Fin r) : |(N - P) i j| ≤ C * e ^ 2 :=
    (square_root_sub_entry_le hPs hN hc (by positivity) hfloor hgap i j).trans_eq (by dsimp only [C]; ring)
  have hNres (i : Fin r) (j : Fin n) : |(N * F - X) i j| ≤ ((r : ℝ) * (C * R) + B) * e := by
    have hid : N * F - X = (N - P) * F + (P * F - X) := by rw [Matrix.sub_mul]; abel
    rw [hid, Matrix.add_apply]
    calc
      _ ≤ |((N - P) * F) i j| + |(P * F - X) i j| := abs_add_le _ _
      _ ≤ (r : ℝ) * ((C * e ^ 2) * R) + B * e := add_le_add (matrix_entry_abs_mul_le hDiff hF i j) (hres i j)
      _ = ((r : ℝ) * (C * R)) * e ^ 2 + B * e := by ring
      _ ≤ ((r : ℝ) * (C * R)) * e + B * e := add_le_add_right (mul_le_mul_of_nonneg_left heSq (by positivity)) _
      _ = _ := by ring
  refine ⟨hN', fun i j => ?_⟩
  have hId : F - N⁻¹ * X = N⁻¹ * (N * F - X) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left N F hN'.det_pos.ne'.isUnit]
  rw [hId]
  exact (matrix_entry_abs_mul_le (inverse_entry_le_of_square_floor hN' (half_pos hc) hNfloor) hNres i j).trans_eq
    (by dsimp only [C]; ring)
theorem IsSolution.eventually_endpointSlowDynamics {κ : ℝ} (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse (1 / 2) M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let X := fun s => Vᵀ * W s
      let N := idealEndpointLateral (X t)
      let E := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) N
      N.PosDef ∧
        (∀ i j, HasDerivWithinAt (fun s => X s i j) ((idealSlowFeedforward A (X t) N + E) i j) (Ici 0) t) ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-t)) := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  let Dfull := defect (1 / 2) (W 0) (M 0)
  let D₀ := compress V Dfull
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDs : Dfull.IsSymm := by
    change Dfullᵀ = Dfull
    simp only [Dfull, defect, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMs]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  have hDcomp : (D₀ + dneg • (1 : Weight r r)).PosSemidef := by
    simpa only [D₀, compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef hD V
  let c := a / 2
  have hc : 0 < c := half_pos ha
  have hct : c < 2 * (1 / 2 : ℝ) * a := by dsimp only [c]; linarith only [ha]
  have hfloor := h.eventually_compress_kernel_lower hτ le_rfl ha.le hdn hct hAs hAfloor hD hK V hV hKV
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (-4 : ℝ) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp hbase
  have hSmall : ∀ᶠ t in atTop, dneg * Real.exp (-(4 * t)) < c ^ 2 - (c / 2) ^ 2 := by
    have hlim : Tendsto (fun t : ℝ => dneg * Real.exp (-(4 * t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDecay.const_mul dneg
    exact (tendsto_order.1 hlim).2 _ (by nlinarith only [sq_pos_of_pos hc])
  obtain ⟨B₀, hB₀, hM₀⟩ := h.uniform_frobenius_sq_bound hτ le_rfl hA.posSemidef
  obtain ⟨B₁, hB₁, hF⟩ := h.uniform_filter_entry_bound hτ le_rfl hA
  obtain ⟨B₂, hB₂, hVt⟩ := fixed_matrix_entry_abs_bound Vᵀ
  obtain ⟨B₃, hB₃, hres⟩ := h.compressed_filter_residual_entry_bound hτ le_rfl hκ hA hdom U V hU hV hproj
  obtain ⟨B₄, hB₄, hDabs⟩ := fixed_matrix_entry_abs_bound D₀
  obtain ⟨B₅, hB₅, hAabs⟩ := fixed_matrix_entry_abs_bound A
  let b := B₀ + 1
  let R := Real.sqrt (b / κ)
  let Fcap := (k : ℝ) * (B₂ * B₁)
  let gap := (d : ℝ) * R ^ 2 + B₄
  let C := (r : ℝ) * ((c / 2)⁻¹ * ((r : ℝ) * (((r : ℝ) * gap / c) * Fcap) + B₃))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hFc : 0 ≤ Fcap := by dsimp only [Fcap]; positivity
  have hgap₀ : 0 ≤ gap := by dsimp only [gap]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨2 * (n : ℝ) * (C * B₅), by positivity, ?_⟩
  filter_upwards [hfloor, hSmall, eventually_ge_atTop (0 : ℝ)] with t hfloor hSmall ht
  let X := Vᵀ * W t
  let F := Vᵀ * filters (W t) (M t)
  let P := compress V (M t)
  let N := idealEndpointLateral X
  let S := Vᵀ * M t * U
  let e := Real.exp (-t)
  let e₄ := Real.exp (-(4 * t))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have heSq : e ^ 2 = Real.exp (-(t / (1 / 2 : ℝ))) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he₄ : e₄ ≤ e ^ 2 := by
    rw [heSq]
    apply Real.exp_le_exp.mpr
    change -(4 * t) ≤ -(t / (1 / 2 : ℝ))
    linarith only [ht]
  have hM := (h t ht).1
  have hMs : (M t).IsSymm := by simpa using hM.isHermitian.eq
  have hPs : P.IsSymm := by
    change Pᵀ = P
    simp only [P, compress, Matrix.transpose_mul, Matrix.transpose_transpose, hMs.eq, Matrix.mul_assoc]
  have hMband : ∑ i, ∑ j, M t i j ^ 2 ≤ B₀ :=
    (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hM₀ t ht)
  have hVcap : (b • (1 : Weight r r) - P).PosSemidef := by
    simpa only [b, P, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound hM hMband) V
  have hCross (i : Fin r) (j : Fin d) : |S i j| ≤ R * e := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR he₀)
    rw [mul_pow]
    change (Vᵀ * M t * U) i j ^ 2 ≤ (Real.sqrt (b / κ)) ^ 2 * e ^ 2
    rw [Real.sq_sqrt (div_nonneg hb hκ.le), heSq]
    exact (h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hVcap i j).trans_eq (by ring)
  have hDproj : compress V (defect (1 / 2) (W t) (M t)) = e₄ • D₀ := by
    rw [h.endpoint_defect_eq hAs ht]
    simp only [e₄, D₀, Dfull, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hNpos : N.PosSemidef := (idealEndpointLateral_spec X).1
  have hN2 : N * N = P * P + S * Sᵀ + e₄ • D₀ := by
    calc
      _ = X * Xᵀ := (idealEndpointLateral_spec X).2
      _ = _ := by
        dsimp only [X]
        rw [endpoint_compressed_gram, compressed_square_eq U V hproj hMs, hDproj]
  have hNfloor : (N * N - (c / 2) ^ 2 • (1 : Weight r r)).PosSemidef := by
    have hGram : (S * Sᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose S
    have hsmall : 0 ≤ c ^ 2 - (c / 2) ^ 2 - e₄ * dneg := by
      change dneg * e₄ < c ^ 2 - (c / 2) ^ 2 at hSmall
      nlinarith only [hSmall]
    have he₄₀ : 0 ≤ e₄ := (Real.exp_pos _).le
    have hp := (((square_floor_of_floor hc hfloor).add hGram).add (psd_scale hDcomp he₄₀)).add
      (psd_scale (Matrix.PosSemidef.one : (1 : Weight r r).PosSemidef) hsmall)
    have heq : P * P - c ^ 2 • (1 : Weight r r) + S * Sᵀ + e₄ • (D₀ + dneg • 1) +
        (c ^ 2 - (c / 2) ^ 2 - e₄ * dneg) • 1 = N * N - (c / 2) ^ 2 • 1 := by
      rw [hN2, smul_add, smul_smul]
      module
    exact heq ▸ hp
  have hGap (i j : Fin r) : |(N * N - P * P) i j| ≤ gap * e ^ 2 := by
    have hs : N * N - P * P = S * Sᵀ + e₄ • D₀ := by rw [hN2]; abel
    rw [hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hGram : |(S * Sᵀ) i j| ≤ ((d : ℝ) * R ^ 2) * e ^ 2 :=
      (matrix_entry_abs_mul_le hCross (fun a b => hCross b a) i j).trans_eq (by ring)
    have hd : |e₄ * D₀ i j| ≤ B₄ * e ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul he₄ (hDabs i j) (abs_nonneg _) (sq_nonneg e)).trans_eq (mul_comm _ _)
    exact ((abs_add_le _ _).trans (add_le_add hGram hd)).trans_eq (by dsimp only [gap]; ring)
  have hFcap (i : Fin r) (j : Fin n) : |F i j| ≤ Fcap := matrix_entry_abs_mul_le hVt (hF t ht) i j
  have hPraw (i : Fin r) (j : Fin n) : |(P * F - X) i j| ≤ B₃ * e := by
    simpa only [P, F, X, e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one] using hres t ht i j
  obtain ⟨hNpd, hApprox⟩ := filter_gap_from_square_gap hPs hNpos hc he₀ he₁ hFc hgap₀ hfloor hNfloor
    hFcap hPraw hGap
  exact ⟨hNpd, h.hasDerivWithinAt_projected_feedforward V N ht, feedforwardError_entry_bound hAabs hApprox⟩
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
private theorem tendsto_matrix_mul {a b c : ℕ} {X : ℝ → Weight a b} {Y : ℝ → Weight b c}
    {P : Weight a b} {Q : Weight b c} (hX : Tendsto X atTop (𝓝 P)) (hY : Tendsto Y atTop (𝓝 Q)) :
    Tendsto (fun t => X t * Y t) atTop (𝓝 (P * Q)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum Finset.univ fun l _ =>
    ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hX) i)) l).mul ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hY) l)) j)
private theorem tendsto_matrix_left_mul {a b c : ℕ} (L : Weight a b) {Y : ℝ → Weight b c}
    {Q : Weight b c} (hY : Tendsto Y atTop (𝓝 Q)) :
    Tendsto (fun t => L * Y t) atTop (𝓝 (L * Q)) := by
  exact tendsto_matrix_mul (show Tendsto (fun _ : ℝ => L) atTop (𝓝 L) from tendsto_const_nhds) hY
private theorem tendsto_matrix_right_mul {a b c : ℕ} (R : Weight b c) {X : ℝ → Weight a b}
    {P : Weight a b} (hX : Tendsto X atTop (𝓝 P)) :
    Tendsto (fun t => X t * R) atTop (𝓝 (P * R)) := by
  exact tendsto_matrix_mul hX (show Tendsto (fun _ : ℝ => R) atTop (𝓝 R) from tendsto_const_nhds)
private theorem tendsto_matrix_transpose {a b : ℕ} {X : ℝ → Weight a b} {P : Weight a b}
    (hX : Tendsto X atTop (𝓝 P)) : Tendsto (fun t => (X t)ᵀ) atTop (𝓝 Pᵀ) :=
  (continuous_id.matrix_transpose.tendsto P).comp hX
private theorem tendsto_matrix_inv {a : ℕ} {X : ℝ → Weight a a} {P : Weight a a}
    (hX : Tendsto X atTop (𝓝 P)) (hP : P.PosDef) : Tendsto (fun t => (X t)⁻¹) atTop (𝓝 P⁻¹) := by
  have hi : ContinuousAt Ring.inverse P.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hP.det_pos.ne'
  exact (continuousAt_matrix_inv P hi).tendsto.comp hX
private theorem tendsto_exp_clock {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t : ℝ => Real.exp (t / τ)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hτ)
private theorem tendsto_originalTime {τ : ℝ} (hτ : 0 < τ) : Tendsto (originalTime τ) atTop atTop :=
  Filter.Tendsto.const_mul_atTop hτ Real.tendsto_log_atTop
private theorem tendsto_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-(t / a))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.exp_neg] using tendsto_inv_atTop_zero.comp (tendsto_exp_clock ha)
private theorem lateral_eq_mul_filters {τ : ℝ} {A : Weight n n} {W : ℝ → Weight k n}
    {M : ℝ → Weight k k} (h : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    M t * filters (W t) (M t) = W t :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (h t ht).1.det_pos.ne'.isUnit
private theorem tendsto_psd_of_squared_limit {N : ℝ → Weight r r} {P : Weight r r} (hP : P.PosDef)
    (hN : ∀ᶠ t in atTop, (N t).PosSemidef)
    (hsquare : Tendsto (fun t => N t * N t) atTop (𝓝 (P * P))) : Tendsto N atTop (𝓝 P) := by
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hP
  have hPs : P.IsSymm := by simpa using hP.isHermitian.eq
  let E := fun t => N t * N t - P * P
  let e := fun t => ∑ i, ∑ j, E t i j ^ 2
  have hconst : Tendsto (fun _ : ℝ => P * P) atTop (𝓝 (P * P)) := tendsto_const_nhds
  have hE : Tendsto E atTop (𝓝 0) := by simpa only [E, sub_self] using hsquare.sub hconst
  have hNorm : Continuous (fun Z : Weight r r => ∑ i, ∑ j, Z i j ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (continuous_apply_apply i j).pow 2
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Matrix.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
      using (hNorm.tendsto (0 : Weight r r)).comp hE
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 he).2 (ε ^ 2 * c ^ 2) (by positivity)
  have hevent : ∀ᶠ t in atTop, dist (N t i j) (P i j) < ε := by
    filter_upwards [hN, hsmall] with t hp ht
    rw [Real.dist_eq]
    apply abs_lt_of_sq_lt_sq _ hε.le
    change (N t - P) i j ^ 2 < ε ^ 2
    calc
      _ ≤ ∑ a, ∑ b, (N t - P) a b ^ 2 := entry_sq_le_frobenius_sq (N t - P) i j
      _ ≤ e t / c ^ 2 := sylvester_gap_frobenius_sq hPs hp hc hfloor
      _ < ε ^ 2 := (div_lt_iff₀ (pow_pos hc 2)).mpr ht
  exact eventually_atTop.1 hevent
private theorem tendsto_matrix_zero_of_sq_le {a b : ℕ} {X : ℝ → Weight a b} {p : ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hX : ∀ᶠ t in atTop, ∀ i j, X t i j ^ 2 ≤ p t) :
    Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 hp).2 (ε ^ 2) (by positivity)
  have he : ∀ᶠ t in atTop, dist (X t i j) 0 < ε := by
    filter_upwards [hX, hsmall] with t hx hsmall
    rw [Real.dist_eq, sub_zero]
    exact abs_lt_of_sq_lt_sq ((hx i j).trans_lt hsmall) hε.le
  exact eventually_atTop.1 he
private theorem tendsto_matrix_zero_of_abs_le {a b : ℕ} {X : ℝ → Weight a b} {p : ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hX : ∀ᶠ t in atTop, ∀ i j, |X t i j| ≤ p t) :
    Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (tendsto_order.1 hp).2 ε hε
  have he : ∀ᶠ t in atTop, dist (X t i j) 0 < ε := by
    filter_upwards [hX, hsmall] with t hx hsmall
    rw [Real.dist_eq, sub_zero]
    exact (hx i j).trans_lt hsmall
  exact eventually_atTop.1 he
private theorem tendsto_lateral_range_blocks {τ κ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    Tendsto (fun t => Vᵀ * M t * U) atTop (𝓝 0) ∧
      Tendsto (fun t => M t * U) atTop (𝓝 0) := by
  let μ := fun t : ℝ => Real.exp (-(t / τ)) / κ
  have hμ : Tendsto μ atTop (𝓝 0) := by simpa only [zero_div] using (tendsto_decay hτ).div_const κ
  have hUU : Tendsto (fun t => compress U (M t)) atTop (𝓝 0) := by
    apply tendsto_matrix_zero_of_sq_le (p := fun t => μ t ^ 2)
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hμ.pow 2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      intro i j
      have hcap := h.compress_range_le hτ hκ U hdom hU ht
      have hμ' : 0 ≤ μ t := div_nonneg (Real.exp_pos _).le hκ.le
      simpa only [pow_two, μ, compress] using
        HebbianPCA.cross_block_entry_sq_le (h t ht).1.posSemidef U U hμ' hcap hcap i j
  obtain ⟨B, hB, hWB⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  let b := B + 1
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hVU : Tendsto (fun t => Vᵀ * M t * U) atTop (𝓝 0) := by
    apply tendsto_matrix_zero_of_sq_le (p := fun t => b * μ t)
    · simpa only [mul_zero] using hμ.const_mul b
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      intro i j
      have hB' : ∑ a, ∑ l, (M t a l) ^ 2 ≤ B :=
        (le_add_of_nonneg_left (show 0 ≤ ∑ a, ∑ l, (W t a l) ^ 2 by positivity)).trans (hWB t ht)
      have hcap : (b • (1 : Weight r r) - compress V (M t)).PosSemidef := by
        simpa only [b, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hV] using compress_posSemidef (lateral_cap_of_frobenius_bound (h t ht).1 hB') V
      exact h.cross_block_entry_sq_le hτ hκ hb U V hdom hU ht hcap i j
  refine ⟨hVU, ?_⟩
  have hsum : Tendsto (fun t => U * compress U (M t) + V * (Vᵀ * M t * U)) atTop (𝓝 0) := by
    simpa only [Matrix.mul_zero, add_zero] using
      (tendsto_matrix_left_mul U hUU).add (tendsto_matrix_left_mul V hVU)
  refine hsum.congr' (Eventually.of_forall fun t => ?_)
  calc
    _ = (U * Uᵀ + V * Vᵀ) * M t * U := by simp only [compress, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hproj, Matrix.one_mul]
private theorem tendsto_lateral_of_frame_limits {τ : ℝ} {A : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M)
    (U : Weight k d) (V : Weight k r) (hproj : U * Uᵀ + V * Vᵀ = 1)
    (hMU : Tendsto (fun t => M t * U) atTop (𝓝 0)) {Nlimit : Weight r r}
    (hP : Tendsto (fun t => compress V (M t)) atTop (𝓝 Nlimit)) :
    Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) := by
  have hUM : Tendsto (fun t => Uᵀ * M t) atTop (𝓝 0) := by
    have ht := tendsto_matrix_transpose hMU
    simp only [Matrix.transpose_zero] at ht
    refine ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    have hM : (M t)ᵀ = M t := by simpa using (h t ht).1.isHermitian.eq
    rw [Matrix.transpose_mul, hM]
  have hUleft := tendsto_matrix_left_mul U hUM
  have hMUr := tendsto_matrix_right_mul Uᵀ hMU
  have hMUV := tendsto_matrix_right_mul (V * Vᵀ) hUleft
  have hVV := tendsto_matrix_right_mul Vᵀ (tendsto_matrix_left_mul V hP)
  have h := (hMUr.add hMUV).add hVV
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  calc
    _ = M t * (U * Uᵀ) + (U * Uᵀ + V * Vᵀ) * M t * (V * Vᵀ) := by
      simp only [compress, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    _ = _ := by rw [hproj, Matrix.one_mul, ← Matrix.mul_add, hproj, Matrix.mul_one]
theorem IsSolution.reconstruct_limits_of_projected_gram_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {Xlimit : Weight r n} {Nlimit : Weight r r} (hNlimit : Nlimit.PosDef)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hM2 : Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit))) :
    let F := V * (Nlimit⁻¹ * Xlimit)
    Tendsto W atTop (𝓝 (V * Xlimit)) ∧ Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) ∧
      Tendsto (fun t => filters (W t) (M t)) atTop (𝓝 F) ∧
      Tendsto (weightedFilters τ C W M) atTop (𝓝 (F * C)) := by
  dsimp only
  let P := fun t => compress V (M t)
  let N := fun t => compressedGramRoot V (M t)
  let S := fun t => Vᵀ * M t * U
  let X := fun t => Vᵀ * W t
  let F := fun t => filters (W t) (M t)
  let Flimit := V * (Nlimit⁻¹ * Xlimit)
  obtain ⟨hS, hMU⟩ := tendsto_lateral_range_blocks hτ hhalf hκ hA.posSemidef h hdom U V hU hV hproj
  have hSsq : Tendsto (fun t => S t * (S t)ᵀ) atTop (𝓝 0) := by
    simpa only [Matrix.transpose_zero, Matrix.zero_mul] using tendsto_matrix_mul hS (tendsto_matrix_transpose hS)
  have hP2 : Tendsto (fun t => P t * P t) atTop (𝓝 (Nlimit * Nlimit)) := by
    have hsub : Tendsto (fun t => compress V (M t * M t) - S t * (S t)ᵀ) atTop (𝓝 (Nlimit * Nlimit)) := by
      simpa only [sub_zero] using hM2.sub hSsq
    refine hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    have hM : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
    rw [compressed_square_eq U V hproj hM, sub_eq_iff_eq_add]
  have hP : Tendsto P atTop (𝓝 Nlimit) := tendsto_psd_of_squared_limit hNlimit
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => compress_posSemidef (h t ht).1.posSemidef V) hP2
  have hN2 : Tendsto (fun t => N t * N t) atTop (𝓝 (Nlimit * Nlimit)) :=
    hM2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (compressedGramRoot_spec V (h _ ht).1).2.symm)
  have hN : Tendsto N atTop (𝓝 Nlimit) := tendsto_psd_of_squared_limit hNlimit
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (compressedGramRoot_spec V (h _ ht).1).1) hN2
  have hM : Tendsto M atTop (𝓝 (V * Nlimit * Vᵀ)) := tendsto_lateral_of_frame_limits h U V hproj hMU hP
  obtain ⟨B, _, hErr⟩ := h.eventually_compressedGramRoot_filter_error hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  have hErrLim : Tendsto (fun t => Vᵀ * F t - (N t)⁻¹ * X t) atTop (𝓝 0) :=
    tendsto_matrix_zero_of_abs_le
      (by simpa only [mul_zero] using (tendsto_decay (show 0 < 2 * τ by positivity)).const_mul B)
      (hErr.mono fun _ hv => hv.2)
  have hFV : Tendsto (fun t => Vᵀ * F t) atTop (𝓝 (Nlimit⁻¹ * Xlimit)) := by
    have hz := hErrLim.add (tendsto_matrix_mul (tendsto_matrix_inv hN hNlimit) hX)
    change Tendsto (fun t => Vᵀ * F t - (N t)⁻¹ * X t + (N t)⁻¹ * X t) atTop
      (𝓝 (0 + Nlimit⁻¹ * Xlimit)) at hz
    simpa only [sub_add_cancel, zero_add] using hz
  have hFU := h.rangeFrame_transpose_mul_filters_tendsto_zero hτ hhalf hκ hA hC hCs hK U hU
  have hF : Tendsto F atTop (𝓝 Flimit) := by
    have hz : Tendsto (fun t => U * (Uᵀ * F t) + V * (Vᵀ * F t)) atTop (𝓝 Flimit) := by
      simpa only [Matrix.mul_zero, zero_add, Flimit] using
        (tendsto_matrix_left_mul U hFU).add (tendsto_matrix_left_mul V hFV)
    refine hz.congr' (Eventually.of_forall fun t => ?_)
    rw [← Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc V Vᵀ, ← Matrix.add_mul, hproj, Matrix.one_mul]
  have hW : Tendsto W atTop (𝓝 (V * Xlimit)) := by
    have he : (V * Nlimit * Vᵀ) * Flimit = V * Xlimit := by
      simp only [Flimit, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
        Matrix.mul_nonsing_inv_cancel_left Nlimit Xlimit hNlimit.det_pos.ne'.isUnit]
    have hh : Tendsto (fun t => M t * F t) atTop (𝓝 (V * Xlimit)) := by
      simpa only [he] using tendsto_matrix_mul hM hF
    exact hh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => lateral_eq_mul_filters h ht)
  have hG : Tendsto (weightedFilters τ C W M) atTop (𝓝 (Flimit * C)) :=
    tendsto_matrix_right_mul C (hF.comp (tendsto_originalTime hτ))
  exact ⟨hW, hM, hF, hG⟩
theorem lift_isEquilibrium {τ : ℝ} {A : Weight n n} (V : Weight k r)
    (hV : Vᵀ * V = 1) (hComplete : V * Vᵀ = 1) {X : Weight r n} {N : Weight r r}
    (hN : N.PosDef) (hXA : X * A = N * X) (hGram : X * Xᵀ = N * N) :
    IsEquilibrium τ A (V * X, V * N * Vᵀ) := by
  let W := V * X
  let M := V * N * Vᵀ
  let F := V * (N⁻¹ * X)
  have hM : M.PosDef := by
    have hm := hN.posSemidef.mul_mul_conjTranspose_same V
    refine ⟨by simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hm.1, ?_⟩
    intro v hv
    have hv' : Vᵀ *ᵥ v ≠ 0 := by
      intro hz
      have he : V *ᵥ (Vᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hComplete, Matrix.one_mulVec]
      rw [hz, Matrix.mulVec_zero] at he
      exact hv he.symm
    have hvec : v ᵥ* V = Vᵀ *ᵥ v := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Vᵀ v
    simp only [star_trivial, M, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec, ← Matrix.mulVec_mulVec]
    simpa only [star_trivial] using hN.2 (Vᵀ *ᵥ v) hv'
  have hMF : M * F = W := by
    simp only [M, F, W, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit]
  have hF : filters W M = F := by
    change M⁻¹ * W = F
    rw [← hMF, Matrix.nonsing_inv_mul_cancel_left M F hM.det_pos.ne'.isUnit]
  have hFA : F * A = W := by
    simp only [F, W, Matrix.mul_assoc]
    rw [hXA, Matrix.nonsing_inv_mul_cancel_left N X hN.det_pos.ne'.isUnit]
  have hNi : N⁻¹ᵀ = N⁻¹ := by simpa using hN.inv.isHermitian.eq
  have hFF : (N⁻¹ * X) * (N⁻¹ * X)ᵀ = 1 := by
    have hd := hN.det_pos.ne'.isUnit
    rw [Matrix.transpose_mul, hNi, Matrix.mul_assoc N⁻¹ X, ← Matrix.mul_assoc X Xᵀ,
      hGram, Matrix.mul_assoc N N N⁻¹, Matrix.nonsing_inv_mul_cancel_left N _ hd,
      Matrix.mul_nonsing_inv N hd]
  have hFG : F * Fᵀ = 1 := by
    change (V * (N⁻¹ * X)) * (V * (N⁻¹ * X))ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc V (N⁻¹ * X), ← Matrix.mul_assoc (N⁻¹ * X),
      hFF, Matrix.one_mul, hComplete]
  have hMi : M⁻¹ᵀ = M⁻¹ := by simpa using hM.inv.isHermitian.eq
  have hCov : M⁻¹ * W * A * Wᵀ * M⁻¹ = F * A * Fᵀ := by
    rw [← hF]
    simp only [filters, Matrix.transpose_mul, hMi, Matrix.mul_assoc]
  change IsEquilibrium τ A (W, M)
  refine ⟨hM, ?_, ?_⟩
  · rw [rhsW, hF, hFA, sub_self, smul_zero]
  · rw [rhsM, hCov, hFA, ← hMF, Matrix.mul_assoc M F Fᵀ, hFG, Matrix.mul_one, sub_self, smul_zero]
private theorem complete_kernel_frame_of_zero {κ : ℝ} (hκ : 0 < κ)
    (U : Weight k d) (V : Weight k r) (hU : ((0 : Weight k k) - κ • (U * Uᵀ)).PosSemidef)
    (hproj : U * Uᵀ + V * Vᵀ = 1) : V * Vᵀ = 1 := by
  let P := U * Uᵀ
  have hP : P.PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose U
  have hzero (x : Fin k → ℝ) : P *ᵥ x = 0 := by
    apply (hP.dotProduct_mulVec_zero_iff x).mp
    have hnonneg := hP.2 x
    have hcomp := hU.2 x
    change 0 ≤ dotProduct (star x) (((0 : Weight k k) - κ • P) *ᵥ x) at hcomp
    simp only [zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec_assoc, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, neg_nonneg] at hcomp
    exact le_antisymm (le_of_not_gt (fun hx => (not_lt_of_ge hcomp) (mul_pos hκ hx))) hnonneg
  have hp : P = 0 := by
    ext i j
    have hx := congrFun (hzero (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.transpose_apply, Pi.zero_apply] using hx
  change P + V * Vᵀ = 1 at hproj
  rwa [hp, zero_add] at hproj
private theorem extendedTrajectory_tends_to_parts {τ : ℝ} {C : Weight n n}
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} {Klimit : Weight k k} {Glimit : Weight k n}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hG : Tendsto (weightedFilters τ C W M) atTop (𝓝 Glimit)) :
    Tendsto (extendedTrajectory τ C W M) atTop (𝓝 ((Glimit, fun ij => Klimit ij.1.1 ij.1.2), 0)) := by
  have hup : Tendsto (fun (u : ℝ) (ij : UpperTriangular k) => scaledInverse τ M u ij.1.1 ij.1.2)
      atTop (𝓝 (fun ij => Klimit ij.1.1 ij.1.2)) :=
    tendsto_pi_nhds.2 fun ij => (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hK) ij.1.1)) ij.1.2
  simpa only [extendedTrajectory, nhds_prod_eq] using (hG.prodMk hup).prodMk
    (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
theorem IsSolution.limit_equilibrium_or_boundary_of_projected_gram_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hKpsd : Klimit.PosSemidef) (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {Xlimit : Weight r n} {Nlimit : Weight r r} (hNlimit : Nlimit.PosDef)
    (hXA : Xlimit * A = Nlimit * Xlimit) (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hM2 : Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit))) :
    (IsEquilibrium τ A (V * Xlimit, V * Nlimit * Vᵀ) ∧
      Tendsto (fun t => (W t, M t)) atTop (𝓝 (V * Xlimit, V * Nlimit * Vᵀ))) ∨
    ∃ p : ExtendedCoordinates k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) ∧
      p.2 = 0 ∧ (symOf p.1.2).PosSemidef ∧ symOf p.1.2 ≠ 0 ∧
      symOf p.1.2 * Matrix.of p.1.1 = 0 ∧ extendedField (2 * τ) A p = 0 := by
  obtain ⟨hW, hM, _, hG⟩ := h.reconstruct_limits_of_projected_gram_limit hτ hhalf hκ hA hC hCs
    hK hdom U V hU hV hKV hproj hNlimit hX hM2
  by_cases hz : Klimit = 0
  · have hU0 : ((0 : Weight k k) - κ • (U * Uᵀ)).PosSemidef := hz ▸ hU
    have hComplete := complete_kernel_frame_of_zero hκ U V hU0 hproj
    exact Or.inl ⟨lift_isEquilibrium V hV hComplete hNlimit hXA hGram,
      by simpa only [nhds_prod_eq] using hW.prodMk hM⟩
  · let Glimit := (V * (Nlimit⁻¹ * Xlimit)) * C
    let p : ExtendedCoordinates k n := ((Glimit, fun ij => Klimit ij.1.1 ij.1.2), 0)
    have hKs : Klimit.IsSymm := by simpa using hKpsd.isHermitian.eq
    have hk : symOf p.1.2 = Klimit := symOf_restrict_upper hKs
    have hKG : symOf p.1.2 * Matrix.of p.1.1 = 0 := by
      change symOf p.1.2 * Glimit = 0
      rw [hk]
      dsimp only [Glimit]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Klimit V, hKV, Matrix.zero_mul, Matrix.zero_mul]
    exact Or.inr ⟨p, extendedTrajectory_tends_to_parts hK hG, rfl, hk ▸ hKpsd, hk ▸ hz, hKG,
      extendedField_eq_zero_on_boundary (2 * τ) A p rfl hKG⟩
theorem IsSolution.projected_gram_limit_of_slow_coordinates {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) {A : Weight n n} {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) (V : Weight k r) {Xlimit : Weight r n} {Nlimit : Weight r r}
    (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit))
    (hT : Tendsto (fun t => compress V (normalizedDefect τ (W t) (M t))) atTop (𝓝 (Nlimit * Nlimit))) :
    Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit)) := by
  let X := fun t => Vᵀ * W t
  let T := fun t => compress V (normalizedDefect τ (W t) (M t))
  let q := 2 * τ
  have hq : q ≠ 0 := by dsimp only [q]; positivity
  have hε : 1 - 2 * τ ≠ 0 := by linarith
  have hs : Tendsto (fun _ : ℝ => 1 - q) atTop (𝓝 (1 - q)) := tendsto_const_nhds
  have hqInv : Tendsto (fun _ : ℝ => q⁻¹) atTop (𝓝 q⁻¹) := tendsto_const_nhds
  have hS := hqInv.smul ((tendsto_matrix_mul hX (tendsto_matrix_transpose hX)).sub (hs.smul hT))
  change Tendsto (fun t => q⁻¹ • (X t * (X t)ᵀ - (1 - q) • T t)) atTop
    (𝓝 (q⁻¹ • (Xlimit * Xlimitᵀ - (1 - q) • (Nlimit * Nlimit)))) at hS
  have he : Nlimit * Nlimit - (1 - q) • (Nlimit * Nlimit) = q • (Nlimit * Nlimit) := by module
  rw [hGram, he, smul_smul, inv_mul_cancel₀ hq, one_smul] at hS
  refine hS.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
  have hM := (h t ht).1
  have hCoord := compressedGramRoot_sq_in_coordinates hε V (W t) hM
  change q • (compressedGramRoot V (M t) * compressedGramRoot V (M t)) =
    X t * (X t)ᵀ - (1 - q) • T t at hCoord
  rw [← hCoord, smul_smul, inv_mul_cancel₀ hq, one_smul, (compressedGramRoot_spec V hM).2]
theorem IsSolution.projected_gram_limit_at_endpoint {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    (V : Weight k r) {Xlimit : Weight r n} {Nlimit : Weight r r}
    (hGram : Xlimit * Xlimitᵀ = Nlimit * Nlimit)
    (hX : Tendsto (fun t => Vᵀ * W t) atTop (𝓝 Xlimit)) :
    Tendsto (fun t => compress V (M t * M t)) atTop (𝓝 (Nlimit * Nlimit)) := by
  let D := fun t => compress V (defect (1 / 2) (W t) (M t))
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    refine (tendsto_decay (show 0 < (1 / 4 : ℝ) by norm_num)).congr fun t => ?_
    congr 1
    ring
  have hD₀ : Tendsto (fun _ : ℝ => D 0) atTop (𝓝 (D 0)) := tendsto_const_nhds
  have hD : Tendsto D atTop (𝓝 0) := by
    have hp : Tendsto (fun t => Real.exp (-(4 * t)) • D 0) atTop (𝓝 0) := by
      simpa only [zero_smul] using hExp.smul hD₀
    refine hp.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    simp only [D, h.endpoint_defect_eq hA ht, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hx := (tendsto_matrix_mul hX (tendsto_matrix_transpose hX)).sub hD
  rw [hGram, sub_zero] at hx
  refine hx.congr' (Eventually.of_forall fun t => ?_)
  change (Vᵀ * W t) * (Vᵀ * W t)ᵀ - D t = compress V (M t * M t)
  simp only [D, compress, defect, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul, Matrix.mul_sub, Matrix.sub_mul]
  abel
end HebbianPCA
end
section
open Asymptotics Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k : ℕ}
noncomputable def psdSquareRoot (A : Weight k k) : Weight k k := by
  classical
  exact if h : A.PosSemidef then h.sqrt else 0
theorem psdSquareRoot_posSemidef (A : Weight k k) : (psdSquareRoot A).PosSemidef := by
  classical
  unfold psdSquareRoot
  split
  · rename_i h
    exact h.posSemidef_sqrt
  · exact Matrix.PosSemidef.zero
theorem psdSquareRoot_sq {A : Weight k k} (hA : A.PosSemidef) :
    psdSquareRoot A * psdSquareRoot A = A := by
  classical
  rw [psdSquareRoot, dif_pos hA]
  simpa only [pow_two] using hA.sq_sqrt
theorem psdSquareRoot_posDef {A : Weight k k} (hA : A.PosDef) : (psdSquareRoot A).PosDef := by
  obtain ⟨a, ha, hlow⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  apply posDef_of_square_floor (psdSquareRoot_posSemidef A) (Real.sqrt_pos.mpr ha)
  rw [psdSquareRoot_sq hA.posSemidef, Real.sq_sqrt ha.le]
  exact hlow
theorem root_floor_of_square_floor {N : Weight k k} (hN : N.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hfloor : (N * N - c ^ 2 • (1 : Weight k k)).PosSemidef) :
    (N - c • (1 : Weight k k)).PosSemidef := by
  let e := hN.isHermitian.eigenvalues
  let U : Weight k k := hN.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, ← Matrix.star_eq_conjTranspose] using
      unitary.coe_mul_star_self hN.isHermitian.eigenvectorUnitary
  have hSpec : N = U * Matrix.diagonal e * Uᴴ := by
    simpa only [U, e, RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose] using
      hN.isHermitian.spectral_theorem
  have he (i : Fin k) : c ≤ e i := by
    let v : Fin k → ℝ := hN.isHermitian.eigenvectorBasis i
    have hv : v ≠ 0 := hN.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    have hEval : N *ᵥ v = e i • v := hN.isHermitian.mulVec_eigenvectorBasis i
    have hEval₂ : (N * N) *ᵥ v = (e i ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hEval, Matrix.mulVec_smul, hEval, smul_smul, pow_two]
    have hq := hfloor.2 v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hEval₂,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sub_mul] at hq
    have hnorm : 0 < dotProduct (star v) v := by
      simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight k k).PosDef).2 v hv
    exact (sq_le_sq₀ hc (hN.eigenvalues_nonneg i)).mp
      (sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hnorm))
  have hDiag : (Matrix.diagonal (fun i => e i - c)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (he i)
  have hShift : Matrix.diagonal (fun _ : Fin k => c) = c • (1 : Weight k k) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have h := hDiag.mul_mul_conjTranspose_same U
  rw [← Matrix.diagonal_sub e (fun _ => c), hShift, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hSpec] at h
  exact h
theorem tendsto_psdSquareRoot_of_posDef {α : Type*} {l : Filter α} {X : α → Weight k k}
    {X₀ : Weight k k} (h₀ : X₀.PosDef) (hX : Tendsto X l (𝓝 X₀))
    (hPSD : ∀ᶠ t in l, (X t).PosSemidef) :
    Tendsto (fun t => psdSquareRoot (X t)) l (𝓝 (psdSquareRoot X₀)) := by
  let R₀ := psdSquareRoot X₀
  have hR₀ := psdSquareRoot_posDef h₀
  have hRs : R₀.IsSymm := by simpa using hR₀.isHermitian.eq
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hR₀
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε * c / ((k : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : (k : ℝ) * δ / c < ε := by
    have he : (k : ℝ) * δ / c = ε * (k : ℝ) / ((k : ℝ) + 1) := by
      dsimp [δ]
      field_simp [hc.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [he]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])
  have hEv : ∀ᶠ t in l, ∀ a b, |X t a b - X₀ a b| ≤ δ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have h := Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hX a) b) δ hδ
    exact h.mono fun t ht => by simpa only [Real.dist_eq] using ht.le
  filter_upwards [hPSD, hEv] with t hpt hClose
  rw [Real.dist_eq]
  change |(psdSquareRoot (X t) - R₀) i j| < ε
  have hSquare : ∀ a b,
      |(psdSquareRoot (X t) * psdSquareRoot (X t) - R₀ * R₀) a b| ≤ δ := by
    rw [psdSquareRoot_sq hpt, psdSquareRoot_sq h₀.posSemidef]
    exact hClose
  exact (square_root_sub_entry_le hRs (psdSquareRoot_posSemidef _) hc hδ.le hfloor hSquare i j).trans_lt hδbound
theorem trace_root_sub_linear (R : Weight k k) {R₀ : Weight k k} (hR₀ : R₀.PosDef) :
    Matrix.trace R = Matrix.trace R₀ + (1 / 2 : ℝ) *
      (Matrix.trace (R₀⁻¹ * (R * R - R₀ * R₀)) - Matrix.trace (R₀⁻¹ * ((R - R₀) * (R - R₀)))) := by
  let D := R - R₀
  have hProd : R * R - R₀ * R₀ = R₀ * D + D * R₀ + D * D := by
    dsimp [D]
    noncomm_ring
  have hFirst : Matrix.trace (R₀⁻¹ * (R₀ * D)) = Matrix.trace D := by
    rw [Matrix.nonsing_inv_mul_cancel_left R₀ D hR₀.det_pos.ne'.isUnit]
  have hSecond : Matrix.trace (R₀⁻¹ * (D * R₀)) = Matrix.trace D := by
    rw [Matrix.trace_mul_cycle', Matrix.mul_nonsing_inv_cancel_left R₀ D hR₀.det_pos.ne'.isUnit]
  rw [hProd]
  simp only [Matrix.mul_add, Matrix.trace_add, hFirst, hSecond]
  change Matrix.trace R = _ + _ * (Matrix.trace D + Matrix.trace D + _ - _)
  simp only [D, Matrix.trace_sub]
  ring
theorem hasDerivWithinAt_trace_psdSquareRoot {X : ℝ → Weight k k} {J : Weight k k}
    {s : Set ℝ} {t₀ : ℝ} (h₀ : (X t₀).PosDef)
    (hPSD : ∀ᶠ t in 𝓝[s] t₀, (X t).PosSemidef)
    (hD : ∀ i j, HasDerivWithinAt (fun t => X t i j) (J i j) s t₀) :
    HasDerivWithinAt (fun t => Matrix.trace (psdSquareRoot (X t)))
      ((1 / 2 : ℝ) * Matrix.trace ((psdSquareRoot (X t₀))⁻¹ * J)) s t₀ := by
  let R := fun t => psdSquareRoot (X t)
  let R₀ := R t₀
  let Δ := fun t => R t - R₀
  let lin := fun t => Matrix.trace (R₀⁻¹ * (X t - X t₀))
  let rem := fun t => Matrix.trace (R₀⁻¹ * (Δ t * Δ t))
  have hR₀ : R₀.PosDef := psdSquareRoot_posDef h₀
  have hRs : R₀.IsSymm := by simpa using hR₀.isHermitian.eq
  obtain ⟨c, hc, hfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hR₀
  have hd : HasDerivWithinAt (fun t i j => X t i j) (fun i j => J i j) s t₀ :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => hD i j
  have hXrate : (fun t => (fun i j => X t i j) - (fun i j => X t₀ i j))
      =O[𝓝[s] t₀] (fun t => t - t₀) := HasDerivAtFilter.isBigO_sub hd
  obtain ⟨C, hC⟩ := hXrate.bound
  have hRootRate (i j : Fin k) : (fun t => Δ t i j) =O[𝓝[s] t₀] (fun t => t - t₀) := by
    refine IsBigO.of_bound ((k : ℝ) * max C 0 / c) ?_
    filter_upwards [hC, hPSD] with t ht hPt
    let δ := max C 0 * |t - t₀|
    have hδ : 0 ≤ δ := mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hClose (a b : Fin k) : |(R t * R t - R₀ * R₀) a b| ≤ δ := by
      dsimp only [R, R₀]
      rw [psdSquareRoot_sq hPt, psdSquareRoot_sq h₀.posSemidef]
      let V : Fin k → Fin k → ℝ := (fun i j => X t i j) - (fun i j => X t₀ i j)
      have hVa := (norm_le_pi_norm (V a) b).trans (norm_le_pi_norm V a)
      have hVa' : ‖V‖ ≤ C * |t - t₀| := by simpa only [V, Real.norm_eq_abs] using ht
      have h := (hVa.trans hVa').trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
      simpa only [V, Pi.sub_apply, Matrix.sub_apply, Real.norm_eq_abs, δ] using h
    have hδ' := square_root_sub_entry_le hRs (psdSquareRoot_posSemidef (X t)) hc hδ hfloor hClose i j
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    change |(R t - R₀) i j| ≤ _
    exact hδ'.trans_eq (by dsimp [δ]; ring)
  have hPow : (fun t : ℝ => (t - t₀) * (t - t₀)) =o[𝓝[s] t₀] (fun t => t - t₀) := by
    have hp : (fun t : ℝ => (t - t₀) ^ 2) =o[𝓝[s] t₀] (fun t => t - t₀) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (isLittleO_pow_sub_sub t₀ (m := 2) (by norm_num)).mono nhdsWithin_le_nhds
    simpa only [pow_two] using hp
  have hRemLittle : rem =o[𝓝[s] t₀] (fun t => t - t₀) := by
    simp only [rem, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    apply IsLittleO.sum
    intro i _
    apply IsLittleO.sum
    intro j _
    apply IsLittleO.sum
    intro a _
    exact (((hRootRate j a).mul (hRootRate a i)).trans_isLittleO hPow).const_mul_left (R₀⁻¹ i j)
  have hRem : HasDerivWithinAt rem 0 s t₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have hZero : rem t₀ = 0 := by
      simp only [rem, Δ, R₀, sub_self, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    simpa only [hZero, smul_zero, sub_zero] using hRemLittle
  have hLin : HasDerivWithinAt lin (Matrix.trace (R₀⁻¹ * J)) s t₀ := by
    simp only [lin, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
        ((hD j i).sub_const (X t₀ j i)).const_mul (R₀⁻¹ i j)
  have hCombined : HasDerivWithinAt (fun t => Matrix.trace R₀ + (1 / 2 : ℝ) * (lin t - rem t))
      ((1 / 2 : ℝ) * Matrix.trace (R₀⁻¹ * J)) s t₀ := by
    simpa only [sub_zero] using (((hLin.sub hRem).const_mul (1 / 2 : ℝ)).const_add (Matrix.trace R₀))
  refine hCombined.congr_of_eventuallyEq (hPSD.mono fun t ht => ?_) ?_
  · have h := trace_root_sub_linear (R t) hR₀
    change Matrix.trace (R t) = _
    simpa only [lin, rem, Δ, R, R₀, psdSquareRoot_sq ht, psdSquareRoot_sq h₀.posSemidef] using h
  · have h := trace_root_sub_linear R₀ hR₀
    change Matrix.trace R₀ = _
    simpa only [lin, rem, Δ, R, R₀, psdSquareRoot_sq h₀.posSemidef] using h
end HebbianPCA
end
section
open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
private theorem normalized_defect_symm (τ : ℝ) (W : Weight k n) {M : Weight k k}
    (hM : M.IsSymm) : (normalizedDefect τ W M).IsSymm := by
  simp only [Matrix.IsSymm, normalizedDefect, defect, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq]
private theorem compress_isSymm {M : Weight k k} (hM : M.IsSymm) (V : Weight k r) :
    (compress V M).IsSymm := by
  simp only [compress, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]
theorem IsSolution.eventually_compressed_square_floor {τ : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1 / 2) {A : Weight n n} (hA : A.PosDef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop,
      (compress V (M t * M t) - c ^ 2 • (1 : Weight r r)).PosSemidef := by
  obtain ⟨a, ha, hAfloor⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hMs₀ : (M 0)ᵀ = M 0 := by simpa using (h 0 left_mem_Ici).1.isHermitian.eq
  have hDs : (defect τ (W 0) (M 0)).IsSymm := by
    simp only [Matrix.IsSymm, defect, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMs₀]
  obtain ⟨dneg, hdn, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDs
  let c := τ * a
  have hc : 0 < c := mul_pos hτ ha
  have hct : c < 2 * τ * a := by dsimp [c]; nlinarith only [mul_pos hτ ha]
  have hP := h.eventually_compress_kernel_lower hτ hhalf ha.le hdn hct hAs hAfloor hD hK V hV hKV
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hP] with t ht hPt
  let C := Vᵀ * M t * U
  have hMs : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
  have hGram : (C * Cᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose C
  rw [compressed_square_eq U V hproj hMs]
  have hp := (square_floor_of_floor hc hPt).add hGram
  have heq : compress V (M t) * compress V (M t) - c ^ 2 • (1 : Weight r r) + C * Cᵀ =
      compress V (M t) * compress V (M t) + C * Cᵀ - c ^ 2 • 1 := by abel
  exact heq ▸ hp
private theorem eventually_matrix_floor_of_forcing {T P : ℝ → Weight r r} {a : ℝ} (ha : 0 < a)
    (hSym : ∀ᶠ t in atTop, (T t).IsSymm)
    (hDer : ∀ᶠ t in atTop, ∀ i j, HasDerivAt (fun s => T s i j) (((4 : ℝ) • (P t - T t)) i j) t)
    (hFloor : ∀ᶠ t in atTop, (P t - a • (1 : Weight r r)).PosSemidef) :
    ∀ᶠ t in atTop, (T t - (a / 2) • (1 : Weight r r)).PosSemidef := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hSym.and (hDer.and hFloor))
  obtain ⟨b, hb, hbFloor⟩ := exists_posSemidef_add_smul_one_of_isSymm (hs s le_rfl).1
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-(4 * (t - s)))) atTop (𝓝 0) := by
    have hTime : Tendsto (fun t : ℝ => t - s) atTop atTop := by
      refine tendsto_atTop.2 fun c => ?_
      filter_upwards [eventually_ge_atTop (c + s)] with t ht
      linarith only [ht]
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp
      (hTime.const_mul_atTop_of_neg (show (-4 : ℝ) < 0 by norm_num))
  have hSmall : ∀ᶠ t in atTop, (a + b) * Real.exp (-(4 * (t - s))) < a / 2 := by
    have hl : Tendsto (fun t : ℝ => (a + b) * Real.exp (-(4 * (t - s)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hDecay.const_mul (a + b)
    exact (tendsto_order.1 hl).2 (a / 2) (half_pos ha)
  filter_upwards [eventually_ge_atTop s, hSmall] with t hst hsmall
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((hs t hst).1.sub (Matrix.isSymm_one.smul (a / 2))).eq
  · intro v
    let normSq := dotProduct v v
    let q (x : ℝ) := dotProduct v (T x *ᵥ v)
    let p (x : ℝ) := dotProduct v (P x *ᵥ v)
    let F (x : ℝ) := Real.exp (4 * (x - s)) * (q x - a * normSq)
    let dF (x : ℝ) := 4 * Real.exp (4 * (x - s)) * (p x - a * normSq)
    have hd (x : ℝ) (hx : s ≤ x) : HasDerivAt F (dF x) x := by
      have hq : HasDerivAt q (4 * (p x - q x)) x := by
        have hv (i : Fin r) : HasDerivAt (fun y => (T y *ᵥ v) i)
            ((((4 : ℝ) • (P x - T x)) *ᵥ v) i) x := by
          simp only [Matrix.mulVec, dotProduct]
          exact HasDerivAt.sum (u := Finset.univ) fun j _ => ((hs x hx).2.1 i j).mul_const (v j)
        have hq' : HasDerivAt q (dotProduct v (((4 : ℝ) • (P x - T x)) *ᵥ v)) x :=
          HasDerivAt.sum (u := Finset.univ) fun i _ => (hv i).const_mul (v i)
        simpa only [Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
          smul_eq_mul, p, q] using hq'
      have he : HasDerivAt (fun y : ℝ => Real.exp (4 * (y - s))) (4 * Real.exp (4 * (x - s))) x := by
        simpa only [one_mul, mul_one, mul_comm] using (((hasDerivAt_id' x).sub_const s).const_mul 4).exp
      convert he.mul (hq.sub_const (a * normSq)) using 1
      dsimp only [dF]
      ring
    have hn (x : ℝ) (hx : s ≤ x) : 0 ≤ dF x := by
      have hq : 0 ≤ p x - a * normSq := by
        simpa only [p, normSq, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] using ((hs x hx).2.2).2 v
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hq
    have hmono : MonotoneOn F (Ici s) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv ▸ hn x (interior_subset hx))
    have hBase := hmono (left_mem_Ici : s ∈ Ici s) (mem_Ici.mpr hst) hst
    have hb' : 0 ≤ q s + b * normSq := by
      simpa only [q, normSq, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using hbFloor.2 v
    have hbase : -(a + b) * normSq ≤ F t := by
      apply le_trans _ hBase
      simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith only [hb']
    have hscaled := mul_le_mul_of_nonneg_left hbase (Real.exp_pos (-(4 * (t - s)))).le
    dsimp only [F] at hscaled
    rw [← mul_assoc (Real.exp _) (Real.exp _) _, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hscaled
    have hp : 0 ≤ normSq := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hsp := mul_le_mul_of_nonneg_right hsmall.le hp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change 0 ≤ q t - a / 2 * normSq
    nlinarith only [hscaled, hsp]
theorem IsSolution.eventually_strict_slow_floors {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop,
      (compress V (normalizedDefect τ (W t) (M t)) - c • (1 : Weight r r)).PosSemidef ∧
      (compress V (M t * M t) - c • (1 : Weight r r)).PosSemidef := by
  obtain ⟨b, hb, hP⟩ := h.eventually_compressed_square_floor hτ hhalf.le hA hK U V hV hKV hproj
  let T := fun t => compress V (normalizedDefect τ (W t) (M t))
  let P := fun t => compress V (M t * M t)
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hε : 1 - 2 * τ ≠ 0 := by linarith only [hhalf]
  have hSym : ∀ᶠ t in atTop, (T t).IsSymm := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hMs : (M t).IsSymm := by simpa using (h t ht).1.isHermitian.eq
    exact compress_isSymm (normalized_defect_symm τ (W t) hMs) V
  have hDer : ∀ᶠ t in atTop, ∀ i j, HasDerivAt (fun s => T s i j) (((4 : ℝ) • (P t - T t)) i j) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j
    have hD := h.hasDerivWithinAt_projected_normalizedDefect hτ.ne' hε hAs V ht.le i j
    dsimp only at hD
    rw [(compressedGramRoot_spec V (h t ht.le).1).2] at hD
    exact hD.hasDerivAt (Ici_mem_nhds ht)
  have hT := eventually_matrix_floor_of_forcing (sq_pos_of_pos hb) hSym hDer hP
  refine ⟨b ^ 2 / 2, half_pos (sq_pos_of_pos hb), ?_⟩
  filter_upwards [hT, hP] with t hTt hPt
  refine ⟨hTt, ?_⟩
  have hRest : 0 ≤ b ^ 2 - b ^ 2 / 2 := sub_nonneg.mpr (div_le_self (sq_nonneg _) (by norm_num))
  have hSum := hPt.add (psd_scale Matrix.PosSemidef.one hRest)
  have he : P t - b ^ 2 • (1 : Weight r r) + (b ^ 2 - b ^ 2 / 2) • 1 = P t - (b ^ 2 / 2) • 1 := by
    module
  exact he ▸ hSum
noncomputable def strictSquareArgument (τ : ℝ) (Y : Weight r n) (T : Weight r r) : Weight r r :=
  (2 * τ)⁻¹ • (Y * Yᵀ - (1 - 2 * τ) • T)
noncomputable def strictSlowEnergy (τ : ℝ) (A : Weight n n) (p : State r n) : ℝ :=
  potential τ A p.1 (psdSquareRoot (strictSquareArgument τ p.1 p.2)) (psdSquareRoot p.2)
noncomputable def strictSlowGradY (A : Weight n n) (Y : Weight r n) (N : Weight r r) : Weight r n :=
  Y * A⁻¹ - N⁻¹ * Y
noncomputable def strictSlowGradT (τ : ℝ) (N S : Weight r r) : Weight r r :=
  ((1 - 2 * τ) / 2) • (N⁻¹ - S⁻¹)
private theorem hasDerivWithinAt_trace_entries {R : ℝ → Weight r r} {J : Weight r r}
    {s : Set ℝ} {t : ℝ} (hR : ∀ i j, HasDerivWithinAt (fun u => R u i j) (J i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (R u)) (Matrix.trace J) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hR i i
private theorem trace_swap_feedforward {B : Weight n n} (hB : B.IsSymm) (Y Z : Weight r n) :
    Matrix.trace (Z * B * Yᵀ) = Matrix.trace (Y * B * Zᵀ) := by
  rw [← Matrix.trace_transpose (Z * B * Yᵀ)]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq, Matrix.mul_assoc]
private theorem trace_swap_lateral {B : Weight r r} (hB : B.IsSymm) (Y Z : Weight r n) :
    Matrix.trace (B * (Z * Yᵀ)) = Matrix.trace (B * (Y * Zᵀ)) := by
  rw [← Matrix.trace_transpose (B * (Z * Yᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB.eq, Matrix.trace_mul_comm (Y * Zᵀ) B]
theorem hasDerivWithinAt_strictSlowEnergy {τ : ℝ} (hτ : τ ≠ 0) {A : Weight n n} (hA : A.PosDef)
    {Y : ℝ → Weight r n} {T : ℝ → Weight r r} {s : Set ℝ} {t : ℝ} {JY : Weight r n}
    {JT : Weight r r} (hY : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (JY i j) s t)
    (hT : ∀ i j, HasDerivWithinAt (fun u => T u i j) (JT i j) s t)
    (hP : (strictSquareArgument τ (Y t) (T t)).PosDef) (hT₀ : (T t).PosDef)
    (hNearP : ∀ᶠ u in 𝓝[s] t, (strictSquareArgument τ (Y u) (T u)).PosSemidef)
    (hNearT : ∀ᶠ u in 𝓝[s] t, (T u).PosSemidef) :
    let N := psdSquareRoot (strictSquareArgument τ (Y t) (T t))
    let S := psdSquareRoot (T t)
    HasDerivWithinAt (fun u => strictSlowEnergy τ A (Y u, T u))
      (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT)) s t := by
  let ε := 1 - 2 * τ
  let q := 2 * τ
  let P := fun u => strictSquareArgument τ (Y u) (T u)
  let N := psdSquareRoot (P t)
  let S := psdSquareRoot (T t)
  let JP := q⁻¹ • (JY * (Y t)ᵀ + Y t * JYᵀ - ε • JT)
  have hq : q ≠ 0 := mul_ne_zero (by norm_num) hτ
  have hN := psdSquareRoot_posDef hP
  have hNs : N⁻¹.IsSymm := by simpa using hN.inv.isHermitian.eq
  have hAs : A⁻¹.IsSymm := by simpa using hA.inv.isHermitian.eq
  have hYT (i : Fin n) (j : Fin r) : HasDerivWithinAt (fun u => (Y u)ᵀ i j) (JYᵀ i j) s t := hY j i
  have hGram := hasDerivWithinAt_matrix_mul_apply hY hYT
  have hPd (i j : Fin r) : HasDerivWithinAt (fun u => P u i j) (JP i j) s t := by
    simpa only [P, strictSquareArgument, JP, q, ε, Matrix.sub_apply, Matrix.smul_apply] using
      ((hGram i j).sub ((hT i j).const_smul ε)).const_smul q⁻¹
  have hNd := hasDerivWithinAt_trace_psdSquareRoot hP hNearP hPd
  have hSd := hasDerivWithinAt_trace_psdSquareRoot hT₀ hNearT hT
  have hYA (i : Fin r) (j : Fin n) : HasDerivWithinAt (fun u => (Y u * A⁻¹) i j) ((JY * A⁻¹) i j) s t := by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply (Y' := (0 : Weight n n)) hY
      (fun a b => hasDerivWithinAt_const t s (A⁻¹ a b)) i j
  have hKd := hasDerivWithinAt_trace_entries (hasDerivWithinAt_matrix_mul_apply hYA hYT)
  have hd := (((hKd.const_mul (1 / 2 : ℝ)).sub (hNd.const_mul q)).sub (hSd.const_mul ε))
  have hAlg :
      (1 / 2 : ℝ) * Matrix.trace (JY * A⁻¹ * (Y t)ᵀ + Y t * A⁻¹ * JYᵀ) -
        q * ((1 / 2 : ℝ) * Matrix.trace (N⁻¹ * JP)) - ε * ((1 / 2 : ℝ) * Matrix.trace (S⁻¹ * JT)) =
      Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT) := by
    have hqFactor : q * ((1 / 2 : ℝ) * q⁻¹) = 1 / 2 := by
      field_simp [hq]
      ring
    simp only [strictSlowGradY, strictSlowGradT, JP, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, smul_eq_mul, trace_swap_feedforward hAs (Y t) JY, trace_swap_lateral hNs (Y t) JY]
    rw [← mul_assoc q (1 / 2 : ℝ), mul_assoc q (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ) q⁻¹,
      ← mul_assoc q ((1 / 2 : ℝ) * q⁻¹), hqFactor, ← Matrix.mul_assoc]
    dsimp only [ε]
    ring
  dsimp only
  change HasDerivWithinAt (fun u => strictSlowEnergy τ A (Y u, T u))
    (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) + Matrix.trace (strictSlowGradT τ N S * JT)) s t
  rw [← hAlg]
  exact hd
noncomputable def strictSlowResidual (τ : ℝ) (A : Weight n n) (p : State r n) : ℝ :=
  let N := psdSquareRoot (strictSquareArgument τ p.1 p.2)
  let S := psdSquareRoot p.2
  Real.sqrt ((∑ i, ∑ j, (strictSlowGradY A p.1 N) i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2))
noncomputable def strictSlowEnergyRate (τ : ℝ) (A : Weight n n) (Y E : Weight r n)
    (N S : Weight r r) : ℝ :=
  let G := strictSlowGradY A Y N
  (-2 : ℝ) * Matrix.trace (G * A * Gᵀ) + Matrix.trace (G * Eᵀ) +
    (2 * (1 - 2 * τ)) * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S))
theorem idealSlowFeedforward_eq_neg_gradient {A : Weight n n} (hA : A.PosDef)
    (Y : Weight r n) (N : Weight r r) :
    idealSlowFeedforward A Y N = (-2 : ℝ) • (strictSlowGradY A Y N * A) := by
  simp only [idealSlowFeedforward, strictSlowGradY, Matrix.sub_mul,
    Matrix.nonsing_inv_mul_cancel_right A Y hA.det_pos.ne'.isUnit]
  module
private theorem strictSlow_energy_gradient_rate {τ : ℝ} {A : Weight n n} (hA : A.PosDef)
    (Y E : Weight r n) (N S : Weight r r) :
    Matrix.trace (strictSlowGradY A Y N * (idealSlowFeedforward A Y N + E)ᵀ) +
      Matrix.trace (strictSlowGradT τ N S * ((4 : ℝ) • (N * N - S * S))) =
      strictSlowEnergyRate τ A Y E N S := by
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  rw [idealSlowFeedforward_eq_neg_gradient hA]
  simp only [strictSlowGradT, strictSlowEnergyRate, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, hAs, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, smul_smul, Matrix.mul_assoc]
  ring
private theorem trace_mul_transpose_eq_sum {a b : ℕ} (X Y : Weight a b) :
    Matrix.trace (X * Yᵀ) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
private theorem trace_weighted_lower {a b : ℕ} {B : Weight b b} (X : Weight a b) {c : ℝ}
    (h : (B - c • (1 : Weight b b)).PosSemidef) :
    c * (∑ i, ∑ j, X i j ^ 2) ≤ Matrix.trace (X * B * Xᵀ) := by
  have hN := trace_psd_nonneg (h.mul_mul_conjTranspose_same X)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, trace_mul_transpose_eq_sum, ← pow_two] using hN
theorem inverse_floor_of_cap {M : Weight r r} (hM : M.PosDef) {b : ℝ} (hb : 0 < b)
    (hcap : (b • (1 : Weight r r) - M).PosSemidef) :
    (M⁻¹ - b⁻¹ • (1 : Weight r r)).PosSemidef := by
  let R := psdSquareRoot M
  have hR := psdSquareRoot_posSemidef M
  have hR2 : R * R = M := psdSquareRoot_sq hM.posSemidef
  have hC := hcap.mul_mul_conjTranspose_same R
  rw [hR.isHermitian.eq] at hC
  have hProd : R * M * R = M * M := by
    nth_rw 1 [← hR2]
    calc
      _ = (R * R) * (R * R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR2]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hR2, hProd] at hC
  have hI := hC.conjTranspose_mul_mul_same M⁻¹
  have hd := hM.det_pos.ne'.isUnit
  have hEq : M⁻¹ * (M * M) * M⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_mul_cancel_left M M hd, Matrix.mul_nonsing_inv M hd]
  rw [hM.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul M hd, Matrix.one_mul, hEq] at hI
  have hScaled := psd_scale hI (inv_nonneg.mpr hb.le)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hScaled
private theorem scalar_cross_le {a x y : ℝ} (ha : 0 < a) :
    x * y ≤ a * x ^ 2 + y ^ 2 / (4 * a) := by
  have hp : 0 ≤ (2 * a * x - y) ^ 2 := sq_nonneg _
  have ha4 : 0 < 4 * a := by positivity
  have hh : x * y - a * x ^ 2 ≤ y ^ 2 / (4 * a) := by
    apply (le_div_iff₀ ha4).2
    nlinarith only [hp]
  linarith only [hh]
theorem strictSlowEnergyRate_le {τ : ℝ} (hε : 0 < 1 - 2 * τ)
    {A : Weight n n} {a b : ℝ} (ha : 0 < a)
    (hAfloor : (A - a • (1 : Weight n n)).PosSemidef)
    (Y E : Weight r n) {N S : Weight r r} (hN : N.PosDef) (hS : S.PosDef)
    (hNfloor : (N⁻¹ - b • (1 : Weight r r)).PosSemidef) {e : ℝ}
    (hError : ∀ i j, |E i j| ≤ e) :
    strictSlowEnergyRate τ A Y E N S ≤
      -min a (2 * (1 - 2 * τ) * b) *
        ((∑ i, ∑ j, (strictSlowGradY A Y N) i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2)) +
      ((r : ℝ) * n / (4 * a)) * e ^ 2 := by
  let G := strictSlowGradY A Y N
  let D := N - S
  let gY := ∑ i, ∑ j, G i j ^ 2
  let gD := ∑ i, ∑ j, D i j ^ 2
  let c := 2 * (1 - 2 * τ)
  have hgY : 0 ≤ gY := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgD : 0 ≤ gD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ c := mul_nonneg (by norm_num) hε.le
  have hA := trace_weighted_lower G hAfloor
  have hDt : Dᵀ = D := by
    have hNs : Nᵀ = N := by simpa using hN.isHermitian.eq
    have hSs : Sᵀ = S := by simpa using hS.isHermitian.eq
    simp only [D, Matrix.transpose_sub, hNs, hSs]
  have hRoot := trace_inv_sub_mul_sq_sub hN hS
  change _ = -Matrix.trace (Dᵀ * N⁻¹ * D) - Matrix.trace (Dᵀ * S⁻¹ * D) at hRoot
  rw [hDt] at hRoot
  have hn : b * gD ≤ Matrix.trace (D * N⁻¹ * D) := by
    simpa only [hDt] using trace_weighted_lower D hNfloor
  have hs : 0 ≤ Matrix.trace (D * S⁻¹ * D) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hDt] using
      trace_psd_nonneg (hS.inv.posSemidef.mul_mul_conjTranspose_same D)
  have hNorm : c * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S)) ≤ -(c * b) * gD := by
    rw [hRoot]
    have hl : -Matrix.trace (D * N⁻¹ * D) - Matrix.trace (D * S⁻¹ * D) ≤ -(b * gD) := by
      linarith only [hn, hs]
    exact (mul_le_mul_of_nonneg_left hl hc).trans_eq (by ring)
  have hCross : Matrix.trace (G * Eᵀ) ≤ a * gY + ((r : ℝ) * n / (4 * a)) * e ^ 2 := by
    rw [trace_mul_transpose_eq_sum]
    calc
      _ ≤ ∑ i, ∑ j, (a * G i j ^ 2 + e ^ 2 / (4 * a)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hE : E i j ^ 2 ≤ e ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hError i j) 2
        exact (scalar_cross_le ha).trans
          (add_le_add_left (div_le_div_of_nonneg_right hE (by positivity : 0 ≤ 4 * a)) _)
      _ = _ := by
        simp only [gY, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  change -2 * Matrix.trace (G * A * Gᵀ) + Matrix.trace (G * Eᵀ) +
    c * Matrix.trace ((N⁻¹ - S⁻¹) * (N * N - S * S)) ≤
      -min a (c * b) * (gY + gD) + _
  have hAd : -2 * Matrix.trace (G * A * Gᵀ) ≤ -2 * (a * gY) :=
    mul_le_mul_of_nonpos_left hA (by norm_num)
  have hminY := mul_le_mul_of_nonneg_right (min_le_left a (c * b)) hgY
  have hminD := mul_le_mul_of_nonneg_right (min_le_right a (c * b)) hgD
  nlinarith only [hCross, hNorm, hAd, hminY, hminD]
theorem posDef_of_positive_floor {P : Weight r r} {c : ℝ} (hc : 0 < c)
    (hFloor : (P - c • (1 : Weight r r)).PosSemidef) : P.PosDef := by
  have h := hFloor.isHermitian.eq
  have hSym : (P - c • (1 : Weight r r)).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSymP : P.IsSymm := by
    simpa only [sub_add_cancel] using hSym.add (Matrix.isSymm_one.smul c)
  refine ⟨(by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSymP.eq), ?_⟩
  intro v hv
  have hv₂ : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight r r).PosDef).2 v hv
  have hlow := hFloor.2 v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hlow
  exact (mul_pos hc hv₂).trans_le hlow
theorem strictSquareArgument_eq_compressed_square {τ : ℝ} (hτ : τ ≠ 0) (hε : 1 - 2 * τ ≠ 0)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    strictSquareArgument τ (Vᵀ * W) (compress V (normalizedDefect τ W M)) = compress V (M * M) := by
  have hsq := compressedGramRoot_sq_in_coordinates hε V W hM
  dsimp only at hsq
  rw [strictSquareArgument, ← hsq, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hτ),
    one_smul, (compressedGramRoot_spec V hM).2]
theorem IsSolution.eventually_strict_slow_energy_rate {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      let Y := fun s => Vᵀ * W s
      let T := fun s => compress V (normalizedDefect τ (W s) (M s))
      let N := psdSquareRoot (strictSquareArgument τ (Y t) (T t))
      let S := psdSquareRoot (T t)
      let E := slowFeedforwardError A (Y t) (Vᵀ * filters (W t) (M t)) N
      let JY := idealSlowFeedforward A (Y t) N + E
      let JT := (4 : ℝ) • (N * N - S * S)
      N.PosDef ∧ S.PosDef ∧
        (∀ i j, HasDerivAt (fun u => Y u i j) (JY i j) t) ∧
        (∀ i j, HasDerivAt (fun u => T u i j) (JT i j) t) ∧
        HasDerivAt (fun u => strictSlowEnergy τ A (Y u, T u)) (strictSlowEnergyRate τ A (Y t) E N S) t ∧
        (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) := by
  obtain ⟨B, hB, hDyn⟩ := h.eventually_slowDynamics hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  obtain ⟨c, hc, hFloors⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨t₀, hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hFloors)
  have hε : 1 - 2 * τ ≠ 0 := by linarith only [hhalf]
  refine ⟨B, hB, ?_⟩
  filter_upwards [hDyn, eventually_gt_atTop (max t₀ 0)] with t htDyn ht
  let Y := fun s => Vᵀ * W s
  let T := fun s => compress V (normalizedDefect τ (W s) (M s))
  let P := fun s => strictSquareArgument τ (Y s) (T s)
  let N := psdSquareRoot (P t)
  let S := psdSquareRoot (T t)
  let E := slowFeedforwardError A (Y t) (Vᵀ * filters (W t) (M t)) N
  let JY := idealSlowFeedforward A (Y t) N + E
  let JT := (4 : ℝ) • (N * N - S * S)
  have ht₀ : t₀ < t := (le_max_left _ _).trans_lt ht
  have htpos : 0 < t := (le_max_right _ _).trans_lt ht
  have huPD (u : ℝ) (hu : t₀ ≤ u) : (P u).PosDef ∧ (T u).PosDef := by
    obtain ⟨hu₀, hT, hP⟩ := hs u hu
    have hEq : P u = compress V (M u * M u) :=
      strictSquareArgument_eq_compressed_square hτ.ne' hε V (W u) (h u hu₀).1
    rw [hEq]
    exact ⟨posDef_of_positive_floor hc hP, posDef_of_positive_floor hc hT⟩
  have hAt := huPD t ht₀.le
  have hN : N.PosDef := psdSquareRoot_posDef hAt.1
  have hS : S.PosDef := psdSquareRoot_posDef hAt.2
  have hNear : ∀ᶠ u in 𝓝[Ici 0] t, (P u).PosDef ∧ (T u).PosDef := by
    have he : ∀ᶠ u in 𝓝[Ici 0] t, t₀ ≤ u := nhdsWithin_le_nhds (Ici_mem_nhds ht₀)
    exact he.mono huPD
  change N.PosDef ∧
      (∀ i j, HasDerivWithinAt (fun u => Y u i j) (JY i j) (Ici 0) t) ∧
      (∀ i j, HasDerivWithinAt (fun u => T u i j) (((4 : ℝ) • (N * N - T t)) i j) (Ici 0) t) ∧
      (∀ i j, |E i j| ≤ B * Real.exp (-(t / (2 * τ)))) at htDyn
  obtain ⟨_, hY', hT', hErr⟩ := htDyn
  have hSsq : S * S = T t := psdSquareRoot_sq hAt.2.posSemidef
  have hT'' (i j : Fin r) : HasDerivWithinAt (fun u => T u i j) (JT i j) (Ici 0) t := by
    simpa only [JT, hSsq] using hT' i j
  have hD := hasDerivWithinAt_strictSlowEnergy hτ.ne' hA hY' hT'' hAt.1 hAt.2
    (hNear.mono fun _ hu => hu.1.posSemidef) (hNear.mono fun _ hu => hu.2.posSemidef)
  change HasDerivWithinAt _ (Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) +
    Matrix.trace (strictSlowGradT τ N S * JT)) _ _ at hD
  have hRate := strictSlow_energy_gradient_rate hA (Y t) E N S (τ := τ)
  change Matrix.trace (strictSlowGradY A (Y t) N * JYᵀ) +
    Matrix.trace (strictSlowGradT τ N S * JT) = strictSlowEnergyRate τ A (Y t) E N S at hRate
  rw [hRate] at hD
  change N.PosDef ∧ S.PosDef ∧ _
  exact ⟨hN, hS, fun i j => (hY' i j).hasDerivAt (Ici_mem_nhds htpos),
    fun i j => (hT'' i j).hasDerivAt (Ici_mem_nhds htpos), hD.hasDerivAt (Ici_mem_nhds htpos), hErr⟩
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
theorem isClosed_posSemidef_matrices (a : ℕ) : IsClosed {X : Weight a a | X.PosSemidef} := by
  have hs : IsClosed {X : Weight a a | Xᴴ = X} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hq (v : Fin a → ℝ) : IsClosed {X : Weight a a | 0 ≤ dotProduct (star v) (X *ᵥ v)} :=
    isClosed_le continuous_const (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const))
  have heq : {X : Weight a a | X.PosSemidef} = {X : Weight a a | Xᴴ = X} ∩
      ⋂ v : Fin a → ℝ, {X : Weight a a | 0 ≤ dotProduct (star v) (X *ᵥ v)} := by
    ext X
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Matrix.PosSemidef, Matrix.IsHermitian]
  rw [heq]
  exact hs.inter (isClosed_iInter hq)
theorem posDef_of_positive_matrix_floor {a : ℕ} {X : Weight a a} {c : ℝ} (hc : 0 < c)
    (hX : (X - c • (1 : Weight a a)).PosSemidef) : X.PosDef := by
  have hP := hX.add (psd_scale (Matrix.PosSemidef.one : (1 : Weight a a).PosSemidef) hc.le)
  rw [sub_add_cancel] at hP
  refine ⟨hP.1, fun v hv => ?_⟩
  have hvpos : 0 < dotProduct (star v) v := by
    simpa only [Matrix.one_mulVec] using (Matrix.PosDef.one : (1 : Weight a a).PosDef).2 v hv
  have hcomp := hX.2 v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hcomp
  exact (mul_pos hc hvpos).trans_le hcomp
private def entryBox (a b : ℕ) (R : ℝ) : Set (Weight a b) :=
  (univ : Set (Fin a)).pi fun _ => (univ : Set (Fin b)).pi fun _ => Icc (-R) R
private theorem isCompact_entryBox (a b : ℕ) (R : ℝ) : IsCompact (entryBox a b R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
private theorem mem_entryBox_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∑ i, ∑ j, X i j ^ 2 ≤ B) : X ∈ entryBox a b (B + 1) := by
  change ∀ i ∈ (univ : Set (Fin a)), ∀ j ∈ (univ : Set (Fin b)), X i j ∈ Icc (-(B + 1)) (B + 1)
  intro i _ j _
  have hx := (entry_sq_le_frobenius_sq X i j).trans hX
  apply abs_le.mp
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hx, hB, sq_nonneg B]
theorem IsSolution.exists_original_weight_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Weight n n} (hA : A.PosSemidef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) :
    ∃ K : Set (State k n), IsCompact K ∧ ∀ t ≥ 0, (W t, M t) ∈ K := by
  obtain ⟨B, hB, hWM⟩ := h.uniform_frobenius_sq_bound hτ hhalf hA
  refine ⟨entryBox k n (B + 1) ×ˢ entryBox k k (B + 1),
    (isCompact_entryBox _ _ _).prod (isCompact_entryBox _ _ _), fun t ht => ?_⟩
  constructor
  · apply mem_entryBox_of_frobenius_sq _ hB
    exact (le_add_of_nonneg_right (show 0 ≤ ∑ i, ∑ j, M t i j ^ 2 by positivity)).trans (hWM t ht)
  · apply mem_entryBox_of_frobenius_sq _ hB
    exact (le_add_of_nonneg_left (show 0 ≤ ∑ i, ∑ j, W t i j ^ 2 by positivity)).trans (hWM t ht)
theorem continuousOn_psdSquareRoot_posDef (a : ℕ) :
    ContinuousOn (fun X : Weight a a => psdSquareRoot X) {X | X.PosDef} := by
  intro X hX
  have hEventually : ∀ᶠ B in 𝓝[{Y : Weight a a | Y.PosDef}] X, B.PosDef := self_mem_nhdsWithin
  exact tendsto_psdSquareRoot_of_posDef hX continuousWithinAt_id
    (hEventually.mono fun _ h => h.posSemidef)
theorem continuousAt_matrix_inverse_posDef {a : ℕ} {X : Weight a a} (hX : X.PosDef) :
    ContinuousAt (fun B : Weight a a => B⁻¹) X := by
  have hi : ContinuousAt Ring.inverse X.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hX.det_pos.ne'
  exact continuousAt_matrix_inv X hi
theorem continuousOn_matrix_inverse_posDef (a : ℕ) :
    ContinuousOn (fun B : Weight a a => B⁻¹) {X | X.PosDef} :=
  fun _ h => (continuousAt_matrix_inverse_posDef h).continuousWithinAt
theorem continuousAt_psdSquareRoot_gram {Y : Weight r n} (hY : (Y * Yᵀ).PosDef) :
    ContinuousAt (fun X : Weight r n => psdSquareRoot (X * Xᵀ)) Y := by
  have hg : Continuous (fun X : Weight r n => X * Xᵀ) := continuous_id.matrix_mul continuous_id.matrix_transpose
  apply tendsto_psdSquareRoot_of_posDef hY (hg.tendsto Y)
  exact Eventually.of_forall fun X => by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X
private theorem endpoint_gram_floor_of_compressed_square_floor {A : Weight n n} (hA : A.IsSymm)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    (V : Weight k r) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ᶠ t in atTop, (compress V (M t * M t) - a ^ 2 • (1 : Weight r r)).PosSemidef) :
    ∀ᶠ t in atTop, ((Vᵀ * W t) * (Vᵀ * W t)ᵀ - (a / 2) ^ 2 • (1 : Weight r r)).PosSemidef := by
  let D₀ := compress V (defect (1 / 2) (W 0) (M 0))
  have hMs : (M 0)ᵀ = M 0 := by
    simpa using (h 0 (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)).1.isHermitian.eq
  have hDsymm : D₀.IsSymm := by
    simp only [D₀, Matrix.IsSymm, compress, defect, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_transpose, hMs, Matrix.mul_assoc]
  obtain ⟨b, hb, hD⟩ := exists_posSemidef_add_smul_one_of_isSymm hDsymm
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (-4 : ℝ) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp hbase
  have hsmall : ∀ᶠ t in atTop, b * Real.exp (-(4 * t)) < a ^ 2 - (a / 2) ^ 2 := by
    have hlim : Tendsto (fun t : ℝ => b * Real.exp (-(4 * t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hExp.const_mul b
    exact (tendsto_order.1 hlim).2 _ (by nlinarith only [sq_pos_of_pos ha])
  filter_upwards [hfloor, hsmall, eventually_ge_atTop (0 : ℝ)] with t hfloor hsmall ht
  let e := Real.exp (-(4 * t))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hg : (Vᵀ * W t) * (Vᵀ * W t)ᵀ = compress V (M t * M t) +
      compress V (defect (1 / 2) (W t) (M t)) := by
    simp only [compress, defect, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hd : compress V (defect (1 / 2) (W t) (M t)) = e • D₀ := by
    simp only [h.endpoint_defect_eq hA ht, e, D₀, compress, Matrix.mul_smul, Matrix.smul_mul]
  have hrest : 0 ≤ a ^ 2 - (a / 2) ^ 2 - e * b := by
    change b * e < a ^ 2 - (a / 2) ^ 2 at hsmall
    nlinarith only [hsmall]
  have hs := (hfloor.add (psd_scale hD he)).add
    (psd_scale (Matrix.PosSemidef.one : (1 : Weight r r).PosSemidef) hrest)
  have hEq : compress V (M t * M t) - a ^ 2 • (1 : Weight r r) + e • (D₀ + b • 1) +
        (a ^ 2 - (a / 2) ^ 2 - e * b) • 1 = (Vᵀ * W t) * (Vᵀ * W t)ᵀ - (a / 2) ^ 2 • 1 := by
    rw [hg, hd, smul_add, smul_smul]
    module
  exact hEq ▸ hs
theorem IsSolution.exists_endpoint_slow_compact {A : Weight n n} (hA : A.PosDef)
    {W : ℝ → Weight k n} {M : ℝ → Weight k k} (h : IsSolution (1 / 2) A W M)
    {Klimit : Weight k k} (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (U : Weight k d) (V : Weight k r) (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0)
    (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : Set (Weight r n), IsCompact K ∧
      (∀ Y ∈ K, (Y * Yᵀ - c ^ 2 • (1 : Weight r r)).PosSemidef) ∧
      ∀ᶠ t in atTop, Vᵀ * W t ∈ K := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨a, ha, hsq⟩ := h.eventually_compressed_square_floor hτ le_rfl hA hK U V hV hKV hproj
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hGram := endpoint_gram_floor_of_compressed_square_floor hAs h V ha hsq
  obtain ⟨K₀, hK₀, hIn⟩ := h.exists_original_weight_compact hτ le_rfl hA.posSemidef
  let Y := fun p : State k n => Vᵀ * p.1
  let D := {X : Weight r n | (X * Xᵀ - (a / 2) ^ 2 • (1 : Weight r r)).PosSemidef}
  have hY : Continuous Y := continuous_const.matrix_mul continuous_fst
  have hClosed : IsClosed D := by
    apply (isClosed_posSemidef_matrices r).preimage
    exact (continuous_id.matrix_mul continuous_id.matrix_transpose).sub continuous_const
  refine ⟨a / 2, half_pos ha, (Y '' K₀) ∩ D, (hK₀.image hY).inter_right hClosed, fun X hx => hx.2, ?_⟩
  filter_upwards [hGram, eventually_ge_atTop (0 : ℝ)] with t hGram ht
  exact ⟨⟨(W t, M t), hIn t ht, rfl⟩, hGram⟩
noncomputable def slowLateralSquare (τ : ℝ) (p : State r n) : Weight r r :=
  (2 * τ)⁻¹ • (p.1 * p.1ᵀ - (1 - 2 * τ) • p.2)
noncomputable def slowDefectRoot (p : State r n) : Weight r r := psdSquareRoot p.2
noncomputable def slowPolarRoot (p : State r n) : Weight r r := psdSquareRoot (p.1 * p.1ᵀ)
noncomputable def slowPolarFrame (p : State r n) : Weight r n := (slowPolarRoot p)⁻¹ * p.1
def strictSlowDomain (τ c : ℝ) : Set (State r n) :=
  {p | (p.2 - c • (1 : Weight r r)).PosSemidef ∧
    (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef ∧
    (p.1 * p.1ᵀ - c • (1 : Weight r r)).PosSemidef}
theorem idealSlowLateral_eq_psdSquareRoot (τ : ℝ) (p : State r n) :
    idealSlowLateral τ p.1 p.2 = psdSquareRoot (slowLateralSquare τ p) := rfl
theorem continuous_slowLateralSquare (τ : ℝ) : Continuous (slowLateralSquare (r := r) (n := n) τ) := by
  unfold slowLateralSquare
  fun_prop
theorem isClosed_strictSlowDomain (τ c : ℝ) : IsClosed (strictSlowDomain (r := r) (n := n) τ c) := by
  have hT : IsClosed {p : State r n | (p.2 - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage (continuous_snd.sub continuous_const)
  have hN : IsClosed {p : State r n | (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage ((continuous_slowLateralSquare τ).sub continuous_const)
  have hR : IsClosed {p : State r n | (p.1 * p.1ᵀ - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage
      ((continuous_fst.matrix_mul continuous_fst.matrix_transpose).sub continuous_const)
  exact hT.inter (hN.inter hR)
theorem slowLateralSquare_combination {τ : ℝ} (hτ : 0 < τ) (p : State r n) :
    (2 * τ) • slowLateralSquare τ p + (1 - 2 * τ) • p.2 = p.1 * p.1ᵀ := by
  rw [slowLateralSquare, smul_smul, mul_inv_cancel₀ (by positivity : 2 * τ ≠ 0), one_smul, sub_add_cancel]
theorem slowLateralSquare_eq_compressed_square {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (V : Weight k r) (W : Weight k n) {M : Weight k k} (hM : M.PosDef) :
    slowLateralSquare τ (Vᵀ * W, compress V (normalizedDefect τ W M)) = compress V (M * M) := by
  have he := compressedGramRoot_sq_in_coordinates (show 1 - 2 * τ ≠ 0 by linarith) V W hM
  dsimp only at he
  unfold slowLateralSquare
  dsimp only
  rw [← he, smul_smul, inv_mul_cancel₀ (by positivity : 2 * τ ≠ 0), one_smul,
    (compressedGramRoot_spec V hM).2]
private theorem continuous_project_slow (τ : ℝ) (V : Weight k r) :
    Continuous (fun p : State k n => (Vᵀ * p.1, compress V (normalizedDefect τ p.1 p.2))) := by
  unfold compress normalizedDefect defect
  fun_prop
private theorem IsSolution.exists_strict_slow_domain_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : Set (State r n), IsCompact K ∧ K ⊆ strictSlowDomain τ c ∧
      ∀ᶠ t in atTop, (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))) ∈ K := by
  obtain ⟨c, hc, hFloor⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨K₀, hCompact, hIn⟩ := h.exists_original_weight_compact hτ hhalf.le hA.posSemidef
  let proj := fun p : State k n => (Vᵀ * p.1, compress V (normalizedDefect τ p.1 p.2))
  let K := (proj '' K₀) ∩ strictSlowDomain τ c
  refine ⟨c, hc, K, (hCompact.image (continuous_project_slow τ V)).inter_right (isClosed_strictSlowDomain τ c),
    fun _ hp => hp.2, ?_⟩
  filter_upwards [hFloor, eventually_ge_atTop (0 : ℝ)] with t htFloor ht
  refine ⟨⟨(W t, M t), hIn t ht, rfl⟩, ?_⟩
  let p := proj (W t, M t)
  have hN : (slowLateralSquare τ p - c • (1 : Weight r r)).PosSemidef := by
    simpa only [p, proj, slowLateralSquare_eq_compressed_square hτ hhalf V (W t) (h t ht).1] using htFloor.2
  have hT : (p.2 - c • (1 : Weight r r)).PosSemidef := htFloor.1
  refine ⟨hT, hN, ?_⟩
  have hq : 0 ≤ 2 * τ := by positivity
  have hε : 0 ≤ 1 - 2 * τ := by linarith
  have hh := (psd_scale hN hq).add (psd_scale hT hε)
  have he : (2 * τ) • (slowLateralSquare τ p - c • (1 : Weight r r)) +
      (1 - 2 * τ) • (p.2 - c • (1 : Weight r r)) = p.1 * p.1ᵀ - c • 1 := by
    rw [← slowLateralSquare_combination hτ p]
    module
  exact he ▸ hh
private theorem psdSquareRoot_data_of_floor {a : ℕ} {P : Weight a a} {c : ℝ}
    (hc : 0 < c) (hP : (P - c • (1 : Weight a a)).PosSemidef) :
    (psdSquareRoot P).PosDef ∧ psdSquareRoot P * psdSquareRoot P = P ∧
      (psdSquareRoot P - Real.sqrt c • (1 : Weight a a)).PosSemidef := by
  have h := posDef_of_positive_matrix_floor hc hP
  have he := psdSquareRoot_sq h.posSemidef
  refine ⟨psdSquareRoot_posDef h, he, root_floor_of_square_floor (psdSquareRoot_posSemidef P) (Real.sqrt_nonneg c) ?_⟩
  rwa [he, Real.sq_sqrt hc.le]
theorem strictSlowDomain_root_data {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) {p : State r n}
    (hp : p ∈ strictSlowDomain τ c) :
    let N := idealSlowLateral τ p.1 p.2
    let S := slowDefectRoot p
    let R := slowPolarRoot p
    let Q := slowPolarFrame p
    N.PosDef ∧ S.PosDef ∧ R.PosDef ∧
      (N - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      (S - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      (R - Real.sqrt c • (1 : Weight r r)).PosSemidef ∧
      N * N = slowLateralSquare τ p ∧ S * S = p.2 ∧ R * R = p.1 * p.1ᵀ ∧
      R * R = (2 * τ) • (N * N) + (1 - 2 * τ) • (S * S) ∧ Q * Qᵀ = 1 ∧ p.1 * Qᵀ = R := by
  dsimp only
  rw [idealSlowLateral_eq_psdSquareRoot]
  obtain ⟨hTp, hNp, hRp⟩ := hp
  obtain ⟨hN, hNs, hNc⟩ := psdSquareRoot_data_of_floor hc hNp
  obtain ⟨hS, hSs, hSc⟩ := psdSquareRoot_data_of_floor hc hTp
  obtain ⟨hR, hRs, hRc⟩ := psdSquareRoot_data_of_floor hc hRp
  have hR' : (slowPolarRoot p).PosDef := hR
  have hRs' : slowPolarRoot p * slowPolarRoot p = p.1 * p.1ᵀ := hRs
  obtain ⟨hQQ, hYQ⟩ := polar_rectangular_gram hR' p.1 hRs'.symm
  have he : slowPolarRoot p * slowPolarRoot p =
      (2 * τ) • (psdSquareRoot (slowLateralSquare τ p) * psdSquareRoot (slowLateralSquare τ p)) +
        (1 - 2 * τ) • (slowDefectRoot p * slowDefectRoot p) := by
    rw [hRs', hNs, show slowDefectRoot p * slowDefectRoot p = p.2 from hSs]
    exact (slowLateralSquare_combination hτ p).symm
  exact ⟨hN, hS, hR, hNc, hSc, hRc, hNs, hSs, hRs, he, hQQ, hYQ⟩
theorem continuousOn_strictSlow_root_functions {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {K : Set (State r n)} (hK : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (fun p => idealSlowLateral τ p.1 p.2) K ∧
      ContinuousOn slowDefectRoot K ∧ ContinuousOn slowPolarRoot K ∧
      ContinuousOn (fun p => (idealSlowLateral τ p.1 p.2)⁻¹) K ∧
      ContinuousOn (fun p => (slowDefectRoot p)⁻¹) K ∧ ContinuousOn (fun p => (slowPolarRoot p)⁻¹) K ∧
      ContinuousOn slowPolarFrame K := by
  have hN : ContinuousOn (fun p => idealSlowLateral τ p.1 p.2) K := by
    simp only [idealSlowLateral_eq_psdSquareRoot]
    exact (continuousOn_psdSquareRoot_posDef r).comp' (continuous_slowLateralSquare τ).continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).2.1)
  have hS : ContinuousOn slowDefectRoot K :=
    (continuousOn_psdSquareRoot_posDef r).comp' continuous_snd.continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).1)
  have hR : ContinuousOn slowPolarRoot K :=
    (continuousOn_psdSquareRoot_posDef r).comp' (continuous_fst.matrix_mul continuous_fst.matrix_transpose).continuousOn
      (fun p hp => posDef_of_positive_matrix_floor hc (hK hp).2.2)
  have hNi : ContinuousOn (fun p => (idealSlowLateral τ p.1 p.2)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hN fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).1
  have hSi : ContinuousOn (fun p => (slowDefectRoot p)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hS fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).2.1
  have hRi : ContinuousOn (fun p => (slowPolarRoot p)⁻¹) K :=
    (continuousOn_matrix_inverse_posDef r).comp' hR fun p hp => (strictSlowDomain_root_data hτ hc (hK hp)).2.2.1
  have hmul : Continuous (fun p : Weight r r × Weight r n => p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  have hQ : ContinuousOn slowPolarFrame K := hmul.comp_continuousOn' (hRi.prodMk continuous_fst.continuousOn)
  exact ⟨hN, hS, hR, hNi, hSi, hRi, hQ⟩
theorem continuous_frobenius_sq (a b : ℕ) : Continuous (fun X : Weight a b => ∑ i, ∑ j, X i j ^ 2) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (continuous_apply_apply i j).pow 2
theorem compact_frobenius_sq_bound {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {a b : ℕ} {F : α → Weight a b} (hF : ContinuousOn F K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, (∑ i, ∑ j, F x i j ^ 2) ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image ((continuous_frobenius_sq a b).comp_continuousOn' hF)
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
structure SlowFrobeniusBounds (τ b : ℝ) (p : State r n) : Prop where
  feedforward : (∑ i, ∑ j, p.1 i j ^ 2) ≤ b
  defect : (∑ i, ∑ j, p.2 i j ^ 2) ≤ b
  lateralSquare : (∑ i, ∑ j, slowLateralSquare τ p i j ^ 2) ≤ b
  lateral : (∑ i, ∑ j, idealSlowLateral τ p.1 p.2 i j ^ 2) ≤ b
  defectRoot : (∑ i, ∑ j, slowDefectRoot p i j ^ 2) ≤ b
  polarRoot : (∑ i, ∑ j, slowPolarRoot p i j ^ 2) ≤ b
  lateralInverse : (∑ i, ∑ j, (idealSlowLateral τ p.1 p.2)⁻¹ i j ^ 2) ≤ b
  defectInverse : (∑ i, ∑ j, (slowDefectRoot p)⁻¹ i j ^ 2) ≤ b
  polarInverse : (∑ i, ∑ j, (slowPolarRoot p)⁻¹ i j ^ 2) ≤ b
  polarFrame : (∑ i, ∑ j, slowPolarFrame p i j ^ 2) ≤ b
theorem strictSlow_frobenius_bounds_on_compact {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {K : Set (State r n)} (hK : IsCompact K) (hD : K ⊆ strictSlowDomain τ c) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K, SlowFrobeniusBounds τ b p := by
  obtain ⟨hN, hS, hR, hNi, hSi, hRi, hQ⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  obtain ⟨bY, hbY, cbY⟩ := compact_frobenius_sq_bound hK continuous_fst.continuousOn
  obtain ⟨bT, hbT, cbT⟩ := compact_frobenius_sq_bound hK continuous_snd.continuousOn
  obtain ⟨bP, hbP, cbP⟩ := compact_frobenius_sq_bound hK (continuous_slowLateralSquare τ).continuousOn
  obtain ⟨bN, hbN, cbN⟩ := compact_frobenius_sq_bound hK hN
  obtain ⟨bS, hbS, cbS⟩ := compact_frobenius_sq_bound hK hS
  obtain ⟨bR, hbR, cbR⟩ := compact_frobenius_sq_bound hK hR
  obtain ⟨bNi, hbNi, cbNi⟩ := compact_frobenius_sq_bound hK hNi
  obtain ⟨bSi, hbSi, cbSi⟩ := compact_frobenius_sq_bound hK hSi
  obtain ⟨bRi, hbRi, cbRi⟩ := compact_frobenius_sq_bound hK hRi
  obtain ⟨bQ, hbQ, cbQ⟩ := compact_frobenius_sq_bound hK hQ
  refine ⟨bY + bT + bP + bN + bS + bR + bNi + bSi + bRi + bQ, by positivity, fun p hp => ?_⟩
  refine ⟨(cbY p hp).trans ?_, (cbT p hp).trans ?_, (cbP p hp).trans ?_, (cbN p hp).trans ?_,
    (cbS p hp).trans ?_, (cbR p hp).trans ?_, (cbNi p hp).trans ?_, (cbSi p hp).trans ?_,
    (cbRi p hp).trans ?_, (cbQ p hp).trans ?_⟩
  all_goals linarith only [hbY, hbT, hbP, hbN, hbS, hbR, hbNi, hbSi, hbRi, hbQ]
theorem IsSolution.exists_strict_slow_compact {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit)) (U : Weight k d) (V : Weight k r)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ (c b : ℝ) (K : Set (State r n)), 0 < c ∧ 0 ≤ b ∧ IsCompact K ∧ K ⊆ strictSlowDomain τ c ∧
      (∀ p ∈ K, SlowFrobeniusBounds τ b p) ∧
      ∀ᶠ t in atTop, (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))) ∈ K := by
  obtain ⟨c, hc, K, hKc, hDomain, hTail⟩ := h.exists_strict_slow_domain_compact hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨b, hb, hBounds⟩ := strictSlow_frobenius_bounds_on_compact hτ hc hKc hDomain
  exact ⟨c, b, K, hc, hb, hKc, hDomain, hBounds, hTail⟩
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
noncomputable local instance bundledEndpointConvergenceMatrixInstance1 {m n : Type*} [Fintype m] [Fintype n] : NormedAddCommGroup (Matrix m n ℝ) := Matrix.normedAddCommGroup
noncomputable local instance bundledEndpointConvergenceMatrixInstance2 {m n : Type*} [Fintype m] [Fintype n] : NormedSpace ℝ (Matrix m n ℝ) := Matrix.normedSpace
theorem idealEndpointLateral_eq_psdSquareRoot (X : Weight r n) :
    idealEndpointLateral X = psdSquareRoot (X * Xᵀ) := rfl
private theorem endpoint_gram_posSemidef (X : Weight r n) : (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X
private theorem endpoint_lateral_sq (X : Weight r n) :
    idealEndpointLateral X * idealEndpointLateral X = X * Xᵀ := by
  rw [idealEndpointLateral_eq_psdSquareRoot, psdSquareRoot_sq (endpoint_gram_posSemidef X)]
noncomputable def endpointEnergy (A : Weight n n) (X : Weight r n) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (X * A⁻¹ * Xᵀ) - Matrix.trace (idealEndpointLateral X)
noncomputable def endpointResidual (A : Weight n n) (X : Weight r n) : Weight r n :=
  X * A⁻¹ - (idealEndpointLateral X)⁻¹ * X
noncomputable def endpointResidualSize (A : Weight n n) (X : Weight r n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (endpointResidual A X i j) ^ 2)
private theorem endpoint_trace_derivative {X : ℝ → Weight r r} {H : Weight r r}
    {s : Set ℝ} {t : ℝ}
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (H i j) s t) :
    HasDerivWithinAt (fun u => Matrix.trace (X u)) (Matrix.trace H) s t :=
  HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hX i i
theorem hasDerivWithinAt_endpointEnergy {A : Weight n n} (hA : A.PosDef)
    {X : ℝ → Weight r n} {J : Weight r n} {s : Set ℝ} {t : ℝ}
    (hGram : (X t * (X t)ᵀ).PosDef)
    (hX : ∀ i j, HasDerivWithinAt (fun u => X u i j) (J i j) s t) :
    HasDerivWithinAt (fun u => endpointEnergy A (X u))
      (Matrix.trace (endpointResidual A (X t) * Jᵀ)) s t := by
  let Y := X t
  let N := idealEndpointLateral Y
  have hN : N.PosDef := by
    rw [show N = psdSquareRoot (Y * Yᵀ) from idealEndpointLateral_eq_psdSquareRoot Y]
    exact psdSquareRoot_posDef hGram
  have hXA (i : Fin r) (j : Fin n) : HasDerivWithinAt (fun u => (X u * A⁻¹) i j)
      ((J * A⁻¹) i j) s t := by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivWithinAt_matrix_mul_apply
      (Y' := (0 : Weight n n)) hX (fun a b => hasDerivWithinAt_const t s (A⁻¹ a b)) i j
  have hXT (i : Fin n) (j : Fin r) : HasDerivWithinAt (fun u => (X u)ᵀ i j) (Jᵀ i j) s t :=
    hX j i
  have hKinetic := (endpoint_trace_derivative (hasDerivWithinAt_matrix_mul_apply hXA hXT)).const_mul
    (1 / 2 : ℝ)
  have hRoot := hasDerivWithinAt_trace_psdSquareRoot hGram
    (Eventually.of_forall fun u => endpoint_gram_posSemidef (X u))
    (hasDerivWithinAt_matrix_mul_apply hX hXT)
  have hAinv : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hNinv : N⁻¹ᵀ = N⁻¹ := by simpa using hN.inv.isHermitian.eq
  have hKineticPair : Matrix.trace (J * A⁻¹ * Yᵀ) = Matrix.trace (Y * A⁻¹ * Jᵀ) := by
    rw [← Matrix.trace_transpose (J * A⁻¹ * Yᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAinv, Matrix.mul_assoc]
  have hRootPair : Matrix.trace (N⁻¹ * (J * Yᵀ)) = Matrix.trace ((N⁻¹ * Y) * Jᵀ) := by
    rw [← Matrix.trace_transpose (N⁻¹ * (J * Yᵀ))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hNinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y Jᵀ N⁻¹, Matrix.trace_mul_comm _ N⁻¹]
  have hSlope : (1 / 2 : ℝ) * Matrix.trace (J * A⁻¹ * Yᵀ + Y * A⁻¹ * Jᵀ) -
      (1 / 2 : ℝ) * Matrix.trace (N⁻¹ * (J * Yᵀ + Y * Jᵀ)) =
      Matrix.trace (endpointResidual A Y * Jᵀ) := by
    rw [Matrix.trace_add, hKineticPair, Matrix.mul_add, Matrix.trace_add, hRootPair,
      ← Matrix.mul_assoc N⁻¹ Y Jᵀ]
    simp only [endpointResidual, ← show N = idealEndpointLateral Y from rfl, Matrix.sub_mul,
      Matrix.trace_sub]
    ring
  have hout : HasDerivWithinAt (fun u => endpointEnergy A (X u))
      ((1 / 2 : ℝ) * Matrix.trace (J * A⁻¹ * Yᵀ + Y * A⁻¹ * Jᵀ) -
        (1 / 2 : ℝ) * Matrix.trace (N⁻¹ * (J * Yᵀ + Y * Jᵀ))) s t := by
    simpa only [endpointEnergy, ← idealEndpointLateral_eq_psdSquareRoot] using hKinetic.sub hRoot
  rw [hSlope] at hout
  exact hout
private theorem endpoint_residual_size_nonneg (A : Weight n n) (X : Weight r n) :
    0 ≤ endpointResidualSize A X := Real.sqrt_nonneg _
private theorem endpoint_residual_size_sq (A : Weight n n) (X : Weight r n) :
    endpointResidualSize A X ^ 2 = ∑ i, ∑ j, (endpointResidual A X i j) ^ 2 :=
  Real.sq_sqrt (by positivity)
private theorem endpoint_residual_entry_le (A : Weight n n) (X : Weight r n) (i : Fin r) (j : Fin n) :
    |endpointResidual A X i j| ≤ endpointResidualSize A X := by
  apply abs_le_of_sq_le_sq _ (endpoint_residual_size_nonneg A X)
  rw [endpoint_residual_size_sq]
  exact entry_sq_le_frobenius_sq _ i j
private theorem endpoint_trace_cross_eq (L E : Weight r n) : Matrix.trace (L * Eᵀ) =
    ∑ i, ∑ j, L i j * E i j := rfl
private theorem endpoint_trace_posSemidef {P : Weight r r} (hP : P.PosSemidef) :
    0 ≤ Matrix.trace P := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [Matrix.diag_apply, Matrix.mulVec_single_one, Matrix.transpose_apply, star_trivial,
    single_dotProduct, one_mul] using hP.2 (Pi.single i 1)
private theorem endpoint_trace_weighted_lower {A : Weight n n} {a : ℝ}
    (hFloor : (A - a • (1 : Weight n n)).PosSemidef) (L : Weight r n) :
    a * (∑ i, ∑ j, L i j ^ 2) ≤ Matrix.trace (L * A * Lᵀ) := by
  have h := endpoint_trace_posSemidef (hFloor.mul_mul_conjTranspose_same L)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg, endpoint_trace_cross_eq L L, pow_two] using h
private theorem endpoint_ideal_eq_neg_residual (A : Weight n n) (hA : A.PosDef) (X : Weight r n) :
    idealSlowFeedforward A X (idealEndpointLateral X) =
      (-2 : ℝ) • (endpointResidual A X * A) := by
  simp only [idealSlowFeedforward, endpointResidual, Matrix.sub_mul,
    Matrix.nonsing_inv_mul_cancel_right A X hA.det_pos.ne'.isUnit]
  module
private theorem endpoint_perturbed_energy_bound {A : Weight n n} (hA : A.PosDef) {a : ℝ}
    (ha : 0 < a) (hFloor : (A - a • (1 : Weight n n)).PosSemidef)
    {B : ℝ} (X E : Weight r n) {t : ℝ}
    (hErr : ∀ i j, |E i j| ≤ B * Real.exp (-t)) :
    let J := idealSlowFeedforward A X (idealEndpointLateral X) + E
    let g := endpointResidualSize A X
    let b := (r : ℝ) * n * B
    Matrix.trace (endpointResidual A X * Jᵀ) ≤
      -(a * g ^ 2) + a * (b / (2 * a)) ^ 2 * Real.exp (-2 * t) := by
  let L := endpointResidual A X
  let g := endpointResidualSize A X
  let b := (r : ℝ) * n * B
  let e := Real.exp (-t)
  have hTrace : Matrix.trace (L * Eᵀ) ≤ b * g * e := by
    rw [endpoint_trace_cross_eq]
    calc
      _ ≤ ∑ i : Fin r, ∑ j : Fin n, g * (B * e) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (endpoint_residual_entry_le A X i j) (hErr i j) (abs_nonneg _)
            (endpoint_residual_size_nonneg A X))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
        ring
  have hWeighted : a * g ^ 2 ≤ Matrix.trace (L * A * Lᵀ) := by
    rw [endpoint_residual_size_sq]
    exact endpoint_trace_weighted_lower hFloor L
  have hAs : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hPair : Matrix.trace (L * (idealSlowFeedforward A X (idealEndpointLateral X) + E)ᵀ) =
      -2 * Matrix.trace (L * A * Lᵀ) + Matrix.trace (L * Eᵀ) := by
    rw [endpoint_ideal_eq_neg_residual A hA X]
    simp only [← show L = endpointResidual A X from rfl, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, hAs, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hb' : 2 * a * (b / (2 * a)) = b := by field_simp
  have hYoung : b * g * e ≤ a * g ^ 2 + a * (b / (2 * a)) ^ 2 * e ^ 2 := by
    have hSq := mul_nonneg ha.le (sq_nonneg (g - (b / (2 * a)) * e))
    have heq : a * (g - b / (2 * a) * e) ^ 2 =
        a * g ^ 2 - b * g * e + a * (b / (2 * a)) ^ 2 * e ^ 2 := by
      rw [← hb']
      field_simp [ha.ne']
      ring
    rw [heq] at hSq
    linarith only [hSq]
  have he : e ^ 2 = Real.exp (-2 * t) := by
    rw [show e = Real.exp (-t) from rfl, pow_two, ← Real.exp_add]
    congr 1
    ring
  change Matrix.trace (L * (idealSlowFeedforward A X (idealEndpointLateral X) + E)ᵀ) ≤
    -(a * g ^ 2) + a * (b / (2 * a)) ^ 2 * Real.exp (-2 * t)
  rw [hPair, ← he]
  linarith only [hWeighted, hTrace, hYoung]
private theorem endpoint_perturbed_speed_bound {A : Weight n n} (hA : A.PosDef) {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hAentry : ∀ i j, |A i j| ≤ R) (X E : Weight r n) {t : ℝ}
    (hErr : ∀ i j, |E i j| ≤ B * Real.exp (-t)) :
    ‖idealSlowFeedforward A X (idealEndpointLateral X) + E‖ ≤
      (2 * (n : ℝ) * R + B) * (endpointResidualSize A X + Real.exp (-t)) := by
  let g := endpointResidualSize A X
  let e := Real.exp (-t)
  let b := 2 * (n : ℝ) * R
  have hg := endpoint_residual_size_nonneg A X
  have he := Real.exp_nonneg (-t)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine (Matrix.norm_le_iff (mul_nonneg (add_nonneg hb hB) (add_nonneg hg he))).2 fun i j => ?_
  rw [endpoint_ideal_eq_neg_residual A hA X]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ |(-2 : ℝ) * (endpointResidual A X * A) i j| + |E i j| := abs_add_le _ _
    _ ≤ b * g + B * e := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have h := mul_le_mul_of_nonneg_left
        (matrix_entry_abs_mul_le (endpoint_residual_entry_le A X) hAentry i j) (by norm_num : 0 ≤ (2 : ℝ))
      apply add_le_add _ (hErr i j)
      refine h.trans_eq ?_
      dsimp [b, g]
      ring
    _ ≤ (b + B) * (g + e) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hg)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) he)
private theorem endpoint_residual_eq_zero_of_size {A : Weight n n} {X : Weight r n}
    (hZero : endpointResidualSize A X = 0) : endpointResidual A X = 0 := by
  ext i j
  have h := endpoint_residual_entry_le A X i j
  rw [hZero, abs_nonpos_iff] at h
  exact h
private theorem endpoint_crit_equations {A : Weight n n} (hA : A.PosDef) {X : Weight r n}
    (hGram : (X * Xᵀ).PosDef) (hZero : endpointResidualSize A X = 0) :
    let N := idealEndpointLateral X
    N.PosDef ∧ X * A = N * X ∧ X * Xᵀ = N * N := by
  let N := idealEndpointLateral X
  have hN : N.PosDef := by
    rw [show N = psdSquareRoot (X * Xᵀ) from idealEndpointLateral_eq_psdSquareRoot X]
    exact psdSquareRoot_posDef hGram
  have hZero' : X * A⁻¹ = N⁻¹ * X := sub_eq_zero.mp (endpoint_residual_eq_zero_of_size hZero)
  have hEq : (N⁻¹ * X) * A = X := by
    rw [← hZero', Matrix.nonsing_inv_mul_cancel_right A X hA.det_pos.ne'.isUnit]
  refine ⟨hN, ?_, (endpoint_lateral_sq X).symm⟩
  calc
    X * A = (N * (N⁻¹ * X)) * A := by rw [Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit]
    _ = N * X := by rw [Matrix.mul_assoc, hEq]
private theorem continuousAt_endpoint_lateral {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    ContinuousAt (idealEndpointLateral : Weight r n → Weight r r) X := by
  simpa only [idealEndpointLateral_eq_psdSquareRoot] using continuousAt_psdSquareRoot_gram hX
private theorem endpoint_lateral_posDef {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    (idealEndpointLateral X).PosDef := by
  rw [idealEndpointLateral_eq_psdSquareRoot]
  exact psdSquareRoot_posDef hX
private theorem continuousAt_endpoint_polar {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    ContinuousAt (fun Y : Weight r n => (idealEndpointLateral Y)⁻¹ * Y) X := by
  have hInv := (continuousAt_matrix_inverse_posDef (endpoint_lateral_posDef hX)).comp
    (continuousAt_endpoint_lateral hX)
  have hProd : Continuous (fun Y : Weight r r × Weight r n => Y.1 * Y.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hProd.continuousAt.comp (hInv.prodMk continuous_id.continuousAt)
private theorem continuousAt_endpoint_energy (A : Weight n n) {X : Weight r n}
    (hX : (X * Xᵀ).PosDef) : ContinuousAt (endpointEnergy A : Weight r n → ℝ) X := by
  have hQuad : Continuous (fun Y : Weight r n => Matrix.trace (Y * A⁻¹ * Yᵀ)) :=
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose).matrix_trace
  have hTrace : Continuous (Matrix.trace : Weight r r → ℝ) := continuous_id.matrix_trace
  exact (hQuad.continuousAt.const_mul (1 / 2 : ℝ)).sub
    (hTrace.continuousAt.comp (continuousAt_endpoint_lateral hX))
private theorem continuousAt_endpoint_residual_size (A : Weight n n) {X : Weight r n}
    (hX : (X * Xᵀ).PosDef) : ContinuousAt (endpointResidualSize A : Weight r n → ℝ) X := by
  have hLin : Continuous (fun Y : Weight r n => Y * A⁻¹) := continuous_id.matrix_mul continuous_const
  have hRes : ContinuousAt (endpointResidual A : Weight r n → Weight r n) X :=
    hLin.continuousAt.sub (continuousAt_endpoint_polar hX)
  have hSq : Continuous (fun Y : Weight r n => ∑ i, ∑ j, (Y i j) ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2
  exact (Real.continuous_sqrt.comp hSq).continuousAt.comp hRes
private theorem endpoint_polar_data {X : Weight r n} (hX : (X * Xᵀ).PosDef) :
    let N := idealEndpointLateral X
    let Q := N⁻¹ * X
    Q * Qᵀ = 1 ∧ X * Qᵀ = N ∧ X * (Qᵀ * Q) = X := by
  let N := idealEndpointLateral X
  let Q := N⁻¹ * X
  have hN := endpoint_lateral_posDef hX
  obtain ⟨hQQ, hXQ⟩ := polar_rectangular_gram hN X (endpoint_lateral_sq X).symm
  refine ⟨hQQ, hXQ, ?_⟩
  change X * (Qᵀ * Q) = X
  rw [← Matrix.mul_assoc X Qᵀ Q, hXQ]
  exact Matrix.mul_nonsing_inv_cancel_left N X hN.det_pos.ne'.isUnit
private theorem endpoint_energy_gap_near_critical {A : Weight n n} (hA : A.PosDef)
    {X₀ : Weight r n} (hX₀ : (X₀ * X₀ᵀ).PosDef) (hcrit : endpointResidualSize A X₀ = 0) :
    ∃ C : ℝ, ∀ᶠ X in 𝓝 X₀, (X * Xᵀ).PosDef →
      |endpointEnergy A X - endpointEnergy A X₀| ≤ C * endpointResidualSize A X ^ 2 := by
  let N (X : Weight r n) := idealEndpointLateral X
  let Q (X : Weight r n) := (N X)⁻¹ * X
  have hpol := endpoint_polar_data hX₀
  have hRes : endpointResidual A X₀ = 0 := endpoint_residual_eq_zero_of_size hcrit
  have hQeq : Q X₀ * A = X₀ := by
    rw [show Q X₀ = X₀ * A⁻¹ from (sub_eq_zero.mp hRes).symm,
      Matrix.nonsing_inv_mul_cancel_right A X₀ hA.det_pos.ne'.isUnit]
  have hInv : Q X₀ * A * (1 - (Q X₀)ᵀ * Q X₀) = 0 := by
    rw [hQeq, Matrix.mul_sub, Matrix.mul_one, hpol.2.2, sub_self]
  have hLevel : endpointEnergy A X₀ = -(1 / 2 : ℝ) * Matrix.trace (A * ((Q X₀)ᵀ * Q X₀)) := by
    rw [endpointEnergy, endpoint_potential_square hA _ _ hpol.2.1]
    change (1 / 2 : ℝ) * Matrix.trace (endpointResidual A X₀ * A * (endpointResidual A X₀)ᵀ) -
      (1 / 2 : ℝ) * Matrix.trace (A * ((Q X₀)ᵀ * Q X₀)) = _
    simp only [hRes, Matrix.zero_mul, Matrix.trace_zero, mul_zero, zero_sub, neg_mul]
  obtain ⟨C, _, hC⟩ := eventually_endpoint_energy_gap_le_residual hA hpol.1 hInv
  have hNear := (continuousAt_endpoint_polar hX₀).tendsto.eventually hC
  refine ⟨C, ?_⟩
  filter_upwards [hNear] with X hX hGram
  obtain ⟨hQQ, hXQ, hSupp⟩ := endpoint_polar_data hGram
  rw [endpoint_residual_size_sq, hLevel, neg_mul, sub_neg_eq_add]
  exact hX X (N X) hQQ hXQ hSupp
theorem IsSolution.projected_endpoint_converges {κ : ℝ} (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse (1 / 2) M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse (1 / 2) M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ (X₀ : Weight r n) (N₀ : Weight r r), N₀.PosDef ∧ X₀ * A = N₀ * X₀ ∧
      X₀ * X₀ᵀ = N₀ * N₀ ∧ Tendsto (fun t => Vᵀ * W t) atTop (𝓝 X₀) := by
  obtain ⟨a, ha, hAlo⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  obtain ⟨R, hR, hAhi⟩ := fixed_matrix_entry_abs_bound A
  obtain ⟨c, hc, K, hKcomp, hKfloor, hKtail⟩ := h.exists_endpoint_slow_compact hA hK U V hV hKV hproj
  obtain ⟨B, hB, hDyn⟩ := h.eventually_endpointSlowDynamics hκ hA hK hdom U V hU hV hKV hproj
  let X (t : ℝ) := Vᵀ * W t
  let J (t : ℝ) := Vᵀ * rhsW A (W t) (M t)
  let H : Weight r n → ℝ := endpointEnergy A
  let g : Weight r n → ℝ := endpointResidualSize A
  let dH (t : ℝ) := Matrix.trace (endpointResidual A (X t) * (J t)ᵀ)
  let E (t : ℝ) := slowFeedforwardError A (X t) (Vᵀ * filters (W t) (M t)) (idealEndpointLateral (X t))
  let L := 2 * (n : ℝ) * R + B
  let D := a * (((r : ℝ) * (n : ℝ) * B) / (2 * a)) ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ (t : ℝ) : J t = idealSlowFeedforward A (X t) (idealEndpointLateral (X t)) + E t := by
    simp only [J, rhsW, idealSlowFeedforward, E, slowFeedforwardError,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, X]
    module
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hKtail.and hDyn)
  let T := max 1 T₀
  have hTone : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hTK (t : ℝ) (ht : t ∈ Ici T) : X t ∈ K := (hT₀ t ((le_max_right _ _).trans ht)).1
  have hGram (x : Weight r n) (hx : x ∈ K) : (x * xᵀ).PosDef :=
    posDef_of_positive_matrix_floor (sq_pos_of_pos hc) (hKfloor x hx)
  have hDerEntries (t : ℝ) (ht : t ∈ Ici T) (i : Fin r) (j : Fin n) :
      HasDerivWithinAt (fun u => X u i j) (J t i j) (Ici 0) t := by
    rw [hJ]
    exact (hT₀ t ((le_max_right _ _).trans ht)).2.2.1 i j
  have hXder (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt X (J t) t := by
    have hw : HasDerivWithinAt X (J t) (Ici 0) t :=
      hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => hDerEntries t ht i j
    exact hw.hasDerivAt (Ici_mem_nhds (hTpos.trans_le ht))
  have hHder (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt (fun u => H (X u)) (dH t) t :=
    (hasDerivWithinAt_endpointEnergy hA (hGram _ (hTK t ht)) (hDerEntries t ht)).hasDerivAt
      (Ici_mem_nhds (hTpos.trans_le ht))
  have hE (t : ℝ) (ht : t ∈ Ici T) : ∀ i j, |E t i j| ≤ B * Real.exp (-t) :=
    (hT₀ t ((le_max_right _ _).trans ht)).2.2.2
  have hDiss (t : ℝ) (ht : t ∈ Ici T) :
      dH t ≤ -(a * (g (X t)) ^ 2) + D * Real.exp (-2 * t) := by
    change Matrix.trace (endpointResidual A (X t) * (J t)ᵀ) ≤ _
    rw [hJ]
    exact endpoint_perturbed_energy_bound hA ha hAlo (X t) (E t) (hE t ht)
  have hSpeed (t : ℝ) (ht : t ∈ Ici T) : ‖J t‖ ≤ L * (g (X t) + Real.exp (-t)) := by
    rw [hJ]
    exact endpoint_perturbed_speed_bound hA hR hB hAhi (X t) (E t) (hE t ht)
  have hHK : ContinuousOn H K := fun x hx =>
    (continuousAt_endpoint_energy A (hGram x hx)).continuousWithinAt
  have hgK : ContinuousOn g K := fun x hx =>
    (continuousAt_endpoint_residual_size A (hGram x hx)).continuousWithinAt
  obtain ⟨upper, hUpper⟩ := hKcomp.bddAbove_image hgK
  let speed := L * (max 0 upper + 1)
  have hSpeed' (t : ℝ) (ht : t ∈ Ici T) : ‖J t‖ ≤ speed := by
    apply (hSpeed t ht).trans
    apply mul_le_mul_of_nonneg_left _ hL
    exact add_le_add ((hUpper (mem_image_of_mem g (hTK t ht))).trans (le_max_right _ _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hTpos.le.trans ht)))
  have hLip : LipschitzOnWith ⟨speed, by dsimp [speed]; positivity⟩ X (Ici T) :=
    (convex_Ici _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hXder t ht).hasDerivWithinAt) (fun t ht => hSpeed' t ht)
  have hUC : UniformContinuousOn (fun t => g (X t)) (Ici T) := by
    rw [Metric.uniformContinuousOn_iff_le]
    intro ε hε
    obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKcomp.uniformContinuousOn_of_continuous hgK) ε hε
    obtain ⟨η, hη, hXη⟩ := Metric.uniformContinuousOn_iff_le.mp hLip.uniformContinuousOn δ hδ
    exact ⟨η, hη, fun t ht u hu htu => hgδ (X t) (hTK t ht) (X u) (hTK u hu) (hXη t ht u hu htu)⟩
  have hLocal (p : Weight r n) (hp : p ∈ K) (hpg : g p = 0) :
      ∃ C : ℝ, ∀ᶠ t in atTop ⊓ comap X (𝓝 p), |H (X t) - H p| ≤ C * (g (X t)) ^ 2 := by
    obtain ⟨C, hC⟩ := endpoint_energy_gap_near_critical hA (hGram p hp) hpg
    have hpX : Tendsto X (atTop ⊓ comap X (𝓝 p)) (𝓝 p) := tendsto_comap.mono_left inf_le_right
    refine ⟨C, ?_⟩
    filter_upwards [hpX.eventually hC, hKtail.filter_mono inf_le_left] with t hNear ht
    exact hNear (hGram (X t) ht)
  obtain ⟨_, ⟨X₀, hXlim⟩, hglim⟩ := finiteLength_of_compact_gradient hKcomp
    (x := X) (z := X) (dx := J) (H := H) (g := g) (b := 1)
    ha zero_lt_one hD hL hTK hHK hgK hUC (fun t _ => endpoint_residual_size_nonneg A (X t))
    hXder hHder (fun t ht => by simpa only [mul_one] using hDiss t ht)
    (fun t ht => by simpa only [neg_one_mul] using hSpeed t ht) hLocal
  have hX₀ : X₀ ∈ K := hKcomp.isClosed.mem_of_tendsto hXlim hKtail
  have hZero : g X₀ = 0 := tendsto_nhds_unique
    ((continuousAt_endpoint_residual_size A (hGram X₀ hX₀)).tendsto.comp hXlim) hglim
  obtain ⟨hN, hEq, hGram₀⟩ := endpoint_crit_equations hA (hGram X₀ hX₀) hZero
  exact ⟨X₀, idealEndpointLateral X₀, hN, hEq, hGram₀, hXlim⟩
theorem IsSolution.endpoint_limit_equilibrium_or_boundary {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution (1 / 2) A W M) :
    (∃ p : State k n, IsEquilibrium (1 / 2) A p ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 p)) ∨
    ∃ p : ExtendedCoordinates k n, Tendsto (extendedTrajectory (1 / 2) C W M) atTop (𝓝 p) ∧
      p.2 = 0 ∧ (symOf p.1.2).PosSemidef ∧ symOf p.1.2 ≠ 0 ∧
      symOf p.1.2 * Matrix.of p.1.1 = 0 ∧ extendedField (2 * (1 / 2)) A p = 0 := by
  have hτ : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨K₀, hKpsd, hK, hDom⟩ := h.scaledInverse_tendsto hτ hA.posSemidef
  obtain ⟨r, d, U, V, κ, hκ, _, hV, _, hProj, hKV, hU⟩ := exists_kernel_range_frames hKpsd
  obtain ⟨X₀, N₀, hN, hEq, hGram, hXlim⟩ :=
    h.projected_endpoint_converges hκ hA hK hDom U V hU hV hKV hProj
  have hAs : A.IsSymm := by simpa using hA.isHermitian.eq
  have hM2 := h.projected_gram_limit_at_endpoint hAs V hGram hXlim
  rcases h.limit_equilibrium_or_boundary_of_projected_gram_limit hτ le_rfl hκ hA hC hCs
    hK hKpsd hDom U V hU hV hKV hProj hN hEq hGram hXlim hM2 with hInter | hBoundary
  · exact Or.inl ⟨(V * X₀, V * N₀ * Vᵀ), hInter⟩
  · exact Or.inr hBoundary
end HebbianPCA
end
section
open Filter Set
open scoped Topology
namespace HebbianPCA
variable {k n : ℕ}
theorem principal_limit_of_classification {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hkn : k < n) {A C : Weight n n} (hA : A.PosDef) (hC : C*C = A) (hCs : C.IsSymm)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    (hclass : ∀ W M, IsSolution τ A W M →
      (∃ s, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t,M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p)) :
    ForAlmostEverySolution (k := k) τ A (ConvergesToPrincipalEquilibrium τ A c) := by
  obtain ⟨Z,hZ,hexcl⟩ := almostEvery_excludes_bad_point_limits hτ hhalf hkn hA hC hCs hc
  refine ⟨Z,hZ,?_⟩
  intro x hx hM W M hs hw₀ hm₀
  obtain ⟨hbound,hinter⟩ := hexcl x hx hM W M hs hw₀ hm₀
  rcases hclass W M hs with ⟨p,he,hl⟩ | ⟨p,hp,hl⟩
  · exact ⟨p,hinter p he hl,hl⟩
  · exact (hbound p hp hl).elim
theorem endpoint_principal_limit (hkn : k < n) {A : Weight n n} (hA : A.PosDef)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k) :
    ForAlmostEverySolution (k := k) (1/2) A (ConvergesToPrincipalEquilibrium (1/2) A c) := by
  obtain ⟨hs,hC⟩ := covariance_sqrt_factor hA.posSemidef
  apply principal_limit_of_classification (by norm_num) le_rfl hkn hA hC hs hc
  intro W M h
  rcases h.endpoint_limit_equilibrium_or_boundary hA hC hs with hgood | ⟨p,hl,hμ,hK,hne,hKG,_⟩
  · exact Or.inl hgood
  · exact Or.inr ⟨p,⟨hμ,hK,hne,hKG⟩,hl⟩
end HebbianPCA
end
section
open scoped BigOperators Matrix
namespace HebbianPCA
variable {a b d r n : ℕ}
private theorem entry_sq_le_sum_sq (X : Weight a b) (i : Fin a) (j : Fin b) :
    X i j ^ 2 ≤ ∑ l, ∑ m, X l m ^ 2 :=
  (Finset.single_le_sum (fun m _ => sq_nonneg (X i m)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => sq_nonneg (X l m))
      (Finset.mem_univ i))
private theorem matrix_mul_entry_norm_le (X : Weight a b) (Y : Weight b d) {x y : ℝ}
    (hx : ∀ i j, ‖X i j‖ ≤ x) (hy : ∀ i j, ‖Y i j‖ ≤ y) (i : Fin a) (j : Fin d) :
    ‖(X * Y) i j‖ ≤ (b : ℝ) * x * y := by
  rw [Matrix.mul_apply]
  calc
    ‖∑ l, X i l * Y l j‖ ≤ ∑ l, ‖X i l * Y l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin b, x * y := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul (hx i l) (hy l j) (norm_nonneg _) ((norm_nonneg _).trans (hx i l))
    _ = (b : ℝ) * x * y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
theorem strictSlowVelocity_norm_le (HY E : Weight r n) (A : Weight n n) (N S : Weight r r)
    {cA cN cS e : ℝ} (hcA : 0 ≤ cA) (he : 0 ≤ e)
    (hA : ∀ i j, ‖A i j‖ ≤ cA) (hN : ∀ i j, ‖N i j‖ ≤ cN)
    (hS : ∀ i j, ‖S i j‖ ≤ cS) (hE : ∀ i j, ‖E i j‖ ≤ e) :
    ‖((fun i j => ((-2 : ℝ) • (HY * A) + E) i j),
        (fun i j => ((4 : ℝ) • (N * N - S * S)) i j))‖ ≤
      max (2 * (n : ℝ) * cA) (4 * (r : ℝ) * (cN + cS)) *
        Real.sqrt ((∑ i, ∑ j, HY i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2)) + e := by
  let g := Real.sqrt ((∑ i, ∑ j, HY i j ^ 2) + (∑ i, ∑ j, (N - S) i j ^ 2))
  let L := max (2 * (n : ℝ) * cA) (4 * (r : ℝ) * (cN + cS))
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hL : 0 ≤ L := (by positivity : 0 ≤ 2 * (n : ℝ) * cA).trans (le_max_left _ _)
  have hgY (i j) : ‖HY i j‖ ≤ g := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((entry_sq_le_sum_sq HY i j).trans (le_add_of_nonneg_right (by positivity)))
  have hgT (i j) : ‖(N - S) i j‖ ≤ g := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((entry_sq_le_sum_sq (N - S) i j).trans (le_add_of_nonneg_left (by positivity)))
  have hSq : N * N - S * S = N * (N - S) + (N - S) * S := by noncomm_ring
  have hTotal : 0 ≤ L * g + e := by positivity
  change _ ≤ L * g + e
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro j
    change ‖((-2 : ℝ) • (HY * A) + E) i j‖ ≤ L * g + e
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ ≤ 2 * ‖(HY * A) i j‖ + ‖E i j‖ := by
        simpa only [norm_mul, norm_neg, Real.norm_ofNat] using
          norm_add_le ((-2 : ℝ) * (HY * A) i j) (E i j)
      _ ≤ 2 * ((n : ℝ) * g * cA) + e :=
        add_le_add (mul_le_mul_of_nonneg_left (matrix_mul_entry_norm_le HY A hgY hA i j) (by norm_num))
          (hE i j)
      _ = (2 * (n : ℝ) * cA) * g + e := by ring
      _ ≤ L * g + e := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hg) _
  · apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hTotal).2
    intro j
    change ‖((4 : ℝ) • (N * N - S * S)) i j‖ ≤ L * g + e
    simp only [hSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_ofNat, Matrix.add_apply]
    calc
      _ ≤ 4 * (‖(N * (N - S)) i j‖ + ‖((N - S) * S) i j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 4 * ((r : ℝ) * cN * g + (r : ℝ) * g * cS) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (matrix_mul_entry_norm_le N (N - S) hN hgT i j)
            (matrix_mul_entry_norm_le (N - S) S hgT hS i j)) (by norm_num)
      _ = (4 * (r : ℝ) * (cN + cS)) * g := by ring
      _ ≤ L * g + e := (mul_le_mul_of_nonneg_right (le_max_right _ _) hg).trans
        (le_add_of_nonneg_right he)
section Frobenius
noncomputable local instance bundledDissipationBoundsMatrixInstance1 {m n : Type*} [Fintype m] [Fintype n] : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
noncomputable local instance bundledDissipationBoundsMatrixInstance2 {m n : Type*} [Fintype m] [Fintype n] : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
private theorem frobenius_norm_sq_eq_entries (X : Weight a b) : ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  have h : ‖X‖ = Real.sqrt (∑ i, ∑ j, X i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sq_sqrt (by positivity)]
theorem inverse_difference_smul_frobenius_sq_le
    (c : ℝ) {N S : Weight r r} (hN : N.PosDef) (hS : S.PosDef) {bN bS : ℝ}
    (hNcap : (∑ i, ∑ j, (N⁻¹) i j ^ 2) ≤ bN)
    (hScap : (∑ i, ∑ j, (S⁻¹) i j ^ 2) ≤ bS) :
    (∑ i, ∑ j, (c • (N⁻¹ - S⁻¹)) i j ^ 2) ≤
      c ^ 2 * bN * bS * (∑ i, ∑ j, (N - S) i j ^ 2) := by
  have hInv : N⁻¹ - S⁻¹ = -(N⁻¹ * (N - S) * S⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul N hN.det_pos.ne'.isUnit,
      one_mul, Matrix.mul_nonsing_inv_cancel_right S _ hS.det_pos.ne'.isUnit, neg_sub]
  have hProd : ‖N⁻¹ * (N - S) * S⁻¹‖ ≤ ‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖ :=
    (Matrix.frobenius_norm_mul (N⁻¹ * (N - S)) S⁻¹).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul N⁻¹ (N - S)) (norm_nonneg _))
  have hNorm : ‖c • (N⁻¹ - S⁻¹)‖ ≤ |c| * (‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖) := by
    rw [hInv, norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hProd (abs_nonneg _)
  rw [← frobenius_norm_sq_eq_entries] at hNcap hScap
  have hbN : 0 ≤ bN := (sq_nonneg _).trans hNcap
  rw [← frobenius_norm_sq_eq_entries, ← frobenius_norm_sq_eq_entries (N - S)]
  calc
    _ ≤ (|c| * (‖N⁻¹‖ * ‖N - S‖ * ‖S⁻¹‖)) ^ 2 := by gcongr
    _ = c ^ 2 * ‖N⁻¹‖ ^ 2 * ‖S⁻¹‖ ^ 2 * ‖N - S‖ ^ 2 := by
      simp only [mul_pow, sq_abs]
      ring
    _ ≤ _ := by gcongr
end Frobenius
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
private theorem matrix_eq_zero_of_sum_sq {a b : ℕ} {X : Weight a b}
    (h : (∑ i, ∑ j, X i j ^ 2) = 0) : X = 0 := by
  have hRow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (X i j)))).mp h
  ext i j
  rw [Matrix.zero_apply]
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (X i l))).mp
    (hRow i (Finset.mem_univ i)) j (Finset.mem_univ j))
theorem tendsto_strictSlowResidual {α : Type*} {l : Filter α} {τ : ℝ} (A : Weight n n)
    {z : α → State r n} {p : State r n} (hz : Tendsto z l (𝓝 p))
    (hP : (slowLateralSquare τ p).PosDef) (hT : p.2.PosDef)
    (hNear : ∀ᶠ t in l, (slowLateralSquare τ (z t)).PosSemidef ∧ (z t).2.PosSemidef) :
    Tendsto (fun t => strictSlowResidual τ A (z t)) l (𝓝 (strictSlowResidual τ A p)) := by
  let N (x : State r n) := psdSquareRoot (slowLateralSquare τ x)
  let S (x : State r n) := psdSquareRoot x.2
  have hN : Tendsto (fun t => N (z t)) l (𝓝 (N p)) :=
    tendsto_psdSquareRoot_of_posDef hP (((continuous_slowLateralSquare τ).tendsto p).comp hz)
      (hNear.mono fun _ ht => ht.1)
  have hS : Tendsto (fun t => S (z t)) l (𝓝 (S p)) :=
    tendsto_psdSquareRoot_of_posDef hT ((continuous_snd.tendsto p).comp hz)
      (hNear.mono fun _ ht => ht.2)
  have hNi := (continuousAt_matrix_inverse_posDef (psdSquareRoot_posDef hP)).tendsto.comp hN
  have hY := (continuous_fst.tendsto p).comp hz
  have hNY : Continuous (fun x : Weight r r × Weight r n => x.1 * x.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hYA : Continuous (fun Y : Weight r n => Y * A⁻¹) := continuous_id.matrix_mul continuous_const
  have hNiY : Tendsto (fun t => ((N (z t))⁻¹, (z t).1)) l (𝓝 ((N p)⁻¹, p.1)) := by
    rw [nhds_prod_eq]
    simpa only [Function.comp_apply] using hNi.prodMk hY
  have hG : Tendsto (fun t => (z t).1 * A⁻¹ - (N (z t))⁻¹ * (z t).1) l
      (𝓝 (p.1 * A⁻¹ - (N p)⁻¹ * p.1)) := by
    simpa only [Function.comp_apply] using
      ((hYA.tendsto p.1).comp hY).sub ((hNY.tendsto ((N p)⁻¹, p.1)).comp hNiY)
  have hGap := hN.sub hS
  have hSquares {a b : ℕ} : Continuous (fun X : Weight a b => ∑ i, ∑ j, X i j ^ 2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_apply_apply i j).pow 2
  have hSize : Continuous (fun x : State r n =>
      Real.sqrt ((∑ i, ∑ j, x.1 i j ^ 2) + (∑ i, ∑ j, x.2 i j ^ 2))) :=
    Real.continuous_sqrt.comp (((hSquares (a := r) (b := n)).comp continuous_fst).add
      ((hSquares (a := r) (b := r)).comp continuous_snd))
  have hPair : Tendsto (fun t => (strictSlowGradY A (z t).1 (N (z t)), N (z t) - S (z t))) l
      (𝓝 (strictSlowGradY A p.1 (N p), N p - S p)) := by
    rw [nhds_prod_eq]
    exact hG.prodMk hGap
  simpa only [Function.comp_apply, strictSlowResidual, strictSquareArgument, slowLateralSquare, N, S] using
    (hSize.tendsto (strictSlowGradY A p.1 (N p), N p - S p)).comp hPair
theorem strictSlowLimit_critical {τ : ℝ} (hτ : 0 < τ) {A : Weight n n} (hA : A.PosDef)
    {p : State r n} (hP : (slowLateralSquare τ p).PosDef) (hT : p.2.PosDef)
    (hZero : strictSlowResidual τ A p = 0) :
    let N := psdSquareRoot (slowLateralSquare τ p)
    N.PosDef ∧ p.1 * A = N * p.1 ∧ p.1 * p.1ᵀ = N * N ∧ p.2 = N * N := by
  let N := psdSquareRoot (slowLateralSquare τ p)
  let S := psdSquareRoot p.2
  let G := strictSlowGradY A p.1 N
  have hGnonneg : 0 ≤ ∑ i, ∑ j, G i j ^ 2 := by positivity
  have hGapNonneg : 0 ≤ ∑ i, ∑ j, (N - S) i j ^ 2 := by positivity
  have hSum := Real.sq_sqrt (add_nonneg hGnonneg hGapNonneg)
  change strictSlowResidual τ A p ^ 2 = _ at hSum
  rw [hZero, zero_pow (by decide : 2 ≠ 0)] at hSum
  have hG : p.1 * A⁻¹ = N⁻¹ * p.1 :=
    sub_eq_zero.mp (matrix_eq_zero_of_sum_sq (show (∑ i, ∑ j, G i j ^ 2) = 0 by linarith))
  have hNS : N = S := sub_eq_zero.mp (matrix_eq_zero_of_sum_sq
    (show (∑ i, ∑ j, (N - S) i j ^ 2) = 0 by linarith))
  have hN := psdSquareRoot_posDef hP
  have hTsq : p.2 = N * N := by
    rw [hNS]
    exact (psdSquareRoot_sq hT.posSemidef).symm
  have hNsq : N * N = slowLateralSquare τ p := psdSquareRoot_sq hP.posSemidef
  have hXA : p.1 * A = N * p.1 := calc
    _ = (N * (N⁻¹ * p.1)) * A := by
      rw [Matrix.mul_nonsing_inv_cancel_left N p.1 hN.det_pos.ne'.isUnit]
    _ = N * (p.1 * A⁻¹ * A) := by rw [Matrix.mul_assoc, hG]
    _ = _ := by rw [Matrix.nonsing_inv_mul_cancel_right A p.1 hA.det_pos.ne'.isUnit]
  refine ⟨hN, hXA, ?_, hTsq⟩
  change p.1 * p.1ᵀ = N * N
  calc
    _ = (2 * τ) • slowLateralSquare τ p + (1 - 2 * τ) • p.2 :=
      (slowLateralSquare_combination hτ p).symm
    _ = (2 * τ) • (N * N) + (1 - 2 * τ) • (N * N) :=
      congrArg₂ (fun P T : Weight r r => (2 * τ) • P + (1 - 2 * τ) • T) hNsq.symm hTsq
    _ = _ := by rw [← add_smul, show 2 * τ + (1 - 2 * τ) = 1 by ring, one_smul]
theorem IsSolution.limit_equilibrium_or_boundary_of_strict_slow_limit {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k} (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hKpsd : Klimit.PosSemidef) (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1)
    {p : State r n}
    (hSlow : Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 p))
    (hRes : Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t,
      compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 0)) :
    (∃ s : State k n, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) := by
  let z (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  obtain ⟨c, hc, hFloors⟩ := h.eventually_strict_slow_floors hτ hhalf hA hK U V hV hKV hproj
  have hCoordFloors : ∀ᶠ t in atTop, ((z t).2 - c • (1 : Weight r r)).PosSemidef ∧
      (slowLateralSquare τ (z t) - c • (1 : Weight r r)).PosSemidef := by
    filter_upwards [hFloors, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
    simpa only [z, slowLateralSquare_eq_compressed_square hτ hhalf V (W t) (h t ht₀).1] using ht
  have hTclosed : IsClosed {x : State r n | (x.2 - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage (continuous_snd.sub continuous_const)
  have hPclosed : IsClosed {x : State r n | (slowLateralSquare τ x - c • (1 : Weight r r)).PosSemidef} :=
    (isClosed_posSemidef_matrices r).preimage ((continuous_slowLateralSquare τ).sub continuous_const)
  have hT : p.2.PosDef := posDef_of_positive_matrix_floor hc
    (hTclosed.mem_of_tendsto hSlow (hCoordFloors.mono fun _ ht => ht.1))
  have hP : (slowLateralSquare τ p).PosDef := posDef_of_positive_matrix_floor hc
    (hPclosed.mem_of_tendsto hSlow (hCoordFloors.mono fun _ ht => ht.2))
  have hNear : ∀ᶠ t in atTop, (slowLateralSquare τ (z t)).PosSemidef ∧ (z t).2.PosSemidef :=
    hCoordFloors.mono fun _ ht => ⟨(posDef_of_positive_matrix_floor hc ht.2).posSemidef,
      (posDef_of_positive_matrix_floor hc ht.1).posSemidef⟩
  have hZero := tendsto_nhds_unique (tendsto_strictSlowResidual A hSlow hP hT hNear) hRes
  obtain ⟨hN, hXA, hGram, hTsq⟩ := strictSlowLimit_critical hτ hA hP hT hZero
  have hX := (continuous_fst.tendsto p).comp hSlow
  have hTlim := (continuous_snd.tendsto p).comp hSlow
  rw [hTsq] at hTlim
  have hP2 := h.projected_gram_limit_of_slow_coordinates hτ hhalf V hGram hX hTlim
  rcases h.limit_equilibrium_or_boundary_of_projected_gram_limit hτ hhalf.le hκ hA hC hCs hK hKpsd
      hdom U V hU hV hKV hproj hN hXA hGram hX hP2 with hi | ⟨y, hy, hclock, hpsd, hne, hkill, _⟩
  · exact Or.inl ⟨_, hi⟩
  · exact Or.inr ⟨y, ⟨hclock, hpsd, hne, hkill⟩, hy⟩
theorem IsSolution.limit_equilibrium_or_boundary_of_strict_projected_convergence {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) {A C : Weight n n} (hA : A.PosDef)
    (hC : C * C = A) (hCs : C.IsSymm) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M)
    (hConvergence : ∀ {r d : ℕ} {κ : ℝ}, 0 < r → 0 < κ → ∀ {Klimit : Weight k k},
      Tendsto (scaledInverse τ M) atTop (𝓝 Klimit) →
      (∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef) →
      ∀ (U : Weight k d) (V : Weight k r), (Klimit - κ • (U * Uᵀ)).PosSemidef →
        Vᵀ * V = 1 → Klimit * V = 0 → U * Uᵀ + V * Vᵀ = 1 →
      ∃ p : State r n, Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))))
        atTop (𝓝 p) ∧ Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t,
          compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 0)) :
    (∃ s : State k n, IsEquilibrium τ A s ∧ Tendsto (fun t => (W t, M t)) atTop (𝓝 s)) ∨
      ∃ p ∈ singularBoundary k n, Tendsto (extendedTrajectory τ C W M) atTop (𝓝 p) := by
  obtain ⟨Klimit, hKpsd, hK, hdom⟩ := h.scaledInverse_tendsto hτ hA.posSemidef
  obtain ⟨r, d, U, V, κ, hκ, _, hV, _, hproj, hKV, hU⟩ := exists_kernel_range_frames hKpsd
  let z (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  have hSlow : ∃ p : State r n, Tendsto z atTop (𝓝 p) ∧
      Tendsto (fun t => strictSlowResidual τ A (z t)) atTop (𝓝 0) := by
    by_cases hr : 0 < r
    · exact hConvergence hr hκ hK hdom U V hU hV hKV hproj
    · have h0 := Nat.eq_zero_of_not_pos hr
      subst r
      refine ⟨(0, 0), tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _), ?_⟩
      exact tendsto_const_nhds.congr fun _ => by simp [strictSlowResidual]
  obtain ⟨p, hp, hRes⟩ := hSlow
  exact h.limit_equilibrium_or_boundary_of_strict_slow_limit hτ hhalf hκ hA hC hCs hK hKpsd
    hdom U V hU hV hKV hproj hp hRes
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {n r : ℕ}
theorem strictSlowResidual_sq (τ : ℝ) (A : Weight n n) (p : State r n) :
    let N := idealSlowLateral τ p.1 p.2
    let S := slowDefectRoot p
    (strictSlowResidual τ A p) ^ 2 =
      (∑ i, ∑ j, (strictSlowGradY A p.1 N) i j ^ 2) + ∑ i, ∑ j, (N - S) i j ^ 2 := by
  dsimp only
  simp only [strictSlowResidual, idealSlowLateral_eq_psdSquareRoot, slowLateralSquare,
    strictSquareArgument, slowDefectRoot]
  exact Real.sq_sqrt (by positivity)
private theorem strictSlowResidual_zero_reference {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {A : Weight n n} (hA : A.PosDef) {p : State r n} (hp : p ∈ strictSlowDomain τ c)
    (hzero : strictSlowResidual τ A p = 0) :
    let Q := slowPolarFrame p
    Q * Qᵀ = 1 ∧ Q * A * (1 - Qᵀ * Q) = 0 ∧
      strictSlowEnergy τ A p = -(1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q)) := by
  let N := idealSlowLateral τ p.1 p.2
  let S := slowDefectRoot p
  let R := slowPolarRoot p
  let Q := slowPolarFrame p
  obtain ⟨hN, hYA, hGram, hT⟩ := strictSlowLimit_critical hτ hA
    (posDef_of_positive_matrix_floor hc hp.2.1) (posDef_of_positive_matrix_floor hc hp.1) hzero
  rw [← idealSlowLateral_eq_psdSquareRoot] at hN hYA hGram hT
  change N.PosDef at hN
  change p.1 * A = N * p.1 at hYA
  change p.1 * p.1ᵀ = N * N at hGram
  change p.2 = N * N at hT
  obtain ⟨_, _, hR, _, _, _, _, _, _, _, hQ, hYQ⟩ := strictSlowDomain_root_data hτ hc hp
  have hRN : R = N := by
    have hP := (posDef_of_positive_matrix_floor hc hp.2.2).posSemidef
    have hh := hN.posSemidef.eq_sqrt_of_sq_eq hP (by simpa only [pow_two] using hGram.symm)
    change psdSquareRoot (p.1 * p.1ᵀ) = N
    rw [psdSquareRoot, dif_pos hP, ← hh]
  have hSN : S = N := by
    have hP := (posDef_of_positive_matrix_floor hc hp.1).posSemidef
    have hh := hN.posSemidef.eq_sqrt_of_sq_eq hP (by simpa only [pow_two] using hT.symm)
    change psdSquareRoot p.2 = N
    rw [psdSquareRoot, dif_pos hP, ← hh]
  have hQeq : Q = N⁻¹ * p.1 := by change R⁻¹ * p.1 = _; rw [hRN]
  have hQA : Q * A = p.1 := by
    rw [hQeq, Matrix.mul_assoc, hYA, Matrix.nonsing_inv_mul_cancel_left N _ hN.det_pos.ne'.isUnit]
  have hYinv : p.1 * A⁻¹ = Q := by
    rw [← hQA, Matrix.mul_nonsing_inv_cancel_right A Q hA.det_pos.ne'.isUnit]
  have hSupport : p.1 * (Qᵀ * Q) = p.1 := by
    rw [← Matrix.mul_assoc, hYQ]
    change R * (R⁻¹ * p.1) = p.1
    rw [Matrix.mul_nonsing_inv_cancel_left R _ hR.det_pos.ne'.isUnit]
  have hZ : Q * A * (1 - Qᵀ * Q) = 0 := by rw [hQA, Matrix.mul_sub, Matrix.mul_one, hSupport, sub_self]
  refine ⟨hQ, hZ, ?_⟩
  have hTraceK : Matrix.trace (p.1 * A⁻¹ * p.1ᵀ) = Matrix.trace R := by
    rw [hYinv, ← Matrix.trace_transpose (Q * p.1ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, hYQ]
  have hTraceP : Matrix.trace (A * (Qᵀ * Q)) = Matrix.trace R := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle A Qᵀ Q, hQA, hYQ]
  change potential τ A p.1 N S = -(1 / 2 : ℝ) * Matrix.trace (A * (Qᵀ * Q))
  rw [hSN, ← hRN, hTraceP]
  unfold potential
  rw [hTraceK]
  ring
theorem strictSlow_local_energy_gap {τ c b : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hc : 0 < c)
    (hb : 0 ≤ b) {A : Weight n n} (hA : A.PosDef) {K : Set (State r n)}
    (hD : K ⊆ strictSlowDomain τ c) (hB : ∀ p ∈ K, SlowFrobeniusBounds τ b p)
    {p : State r n} (hp : p ∈ K) (hzero : strictSlowResidual τ A p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[K] p,
      |strictSlowEnergy τ A x - strictSlowEnergy τ A p| ≤ C * (strictSlowResidual τ A x) ^ 2 := by
  obtain ⟨hQ₀, hZ₀, hE₀⟩ := strictSlowResidual_zero_reference hτ hc hA (hD hp) hzero
  obtain ⟨C, hC, hNear⟩ := eventually_strict_energy_gap_le_residual hA hQ₀ hZ₀
    (show 0 ≤ 2 * τ by positivity) (show 0 < 1 - 2 * τ by linarith) (Real.sqrt_pos.mpr hc) hb
  have hQ : ContinuousOn slowPolarFrame K := (continuousOn_strictSlow_root_functions hτ hc hD).2.2.2.2.2.2
  have hP := (hQ p hp).eventually hNear
  let a := ((1 - 2 * τ) / 2) ^ 2 * b * b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  refine ⟨C * (1 + a), by positivity, ?_⟩
  have hMem : ∀ᶠ x in 𝓝[K] p, x ∈ K := self_mem_nhdsWithin
  filter_upwards [hP, hMem] with x hLocal hx
  let Y := x.1
  let N := idealSlowLateral τ x.1 x.2
  let S := slowDefectRoot x
  let R := slowPolarRoot x
  obtain ⟨hN, hS, hR, hNlow, hSlow, _, _, _, hR2, hCompare, _, _⟩ := strictSlowDomain_root_data hτ hc (hD hx)
  have hCap := hB x hx
  have hg := hLocal Y hR hN hS (show slowPolarFrame x = R⁻¹ * Y from rfl) hR2.symm hNlow hSlow
    hCompare hCap.lateral hCap.defectRoot hCap.lateralInverse hCap.polarInverse hCap.feedforward
  let gY := ∑ i, ∑ j, (strictSlowGradY A Y N) i j ^ 2
  let gD := ∑ i, ∑ j, (N - S) i j ^ 2
  let j := ∑ i, ∑ j, (strictSlowGradT τ N S) i j ^ 2
  have hJ : j ≤ a * gD :=
    inverse_difference_smul_frobenius_sq_le ((1 - 2 * τ) / 2) hN hS hCap.lateralInverse hCap.defectInverse
  have hgY : 0 ≤ gY := by dsimp only [gY]; positivity
  have hgD : 0 ≤ gD := by dsimp only [gD]; positivity
  have hgap : |strictSlowEnergy τ A x - strictSlowEnergy τ A p| ≤ C * (gY + j) := by
    rw [hE₀, neg_mul, sub_neg_eq_add]
    change |potential τ A Y N S + _| ≤ C * (gY + j)
    exact hg
  have hRes := strictSlowResidual_sq τ A x
  change (strictSlowResidual τ A x) ^ 2 = gY + gD at hRes
  rw [hRes]
  refine hgap.trans ?_
  calc
    C * (gY + j) ≤ C * (gY + a * gD) := mul_le_mul_of_nonneg_left (add_le_add_left hJ _) hC
    _ ≤ C * ((1 + a) * (gY + gD)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith only [mul_nonneg ha hgY, hgD]
    _ = _ := by ring
theorem strictSlow_energy_gap_along_tail {τ c b : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2)
    (hc : 0 < c) (hb : 0 ≤ b) {A : Weight n n} (hA : A.PosDef) {K : Set (State r n)}
    (hD : K ⊆ strictSlowDomain τ c) (hB : ∀ p ∈ K, SlowFrobeniusBounds τ b p)
    {z : ℝ → State r n} (hTail : ∀ᶠ t in atTop, z t ∈ K) (p : State r n) (hp : p ∈ K)
    (hzero : strictSlowResidual τ A p = 0) :
    ∃ C : ℝ, ∀ᶠ t in atTop ⊓ comap z (𝓝 p),
      |strictSlowEnergy τ A (z t) - strictSlowEnergy τ A p| ≤ C * (strictSlowResidual τ A (z t)) ^ 2 := by
  obtain ⟨C, _, hNear⟩ := strictSlow_local_energy_gap hτ hhalf hc hb hA hD hB hp hzero
  have hTo : Tendsto z (atTop ⊓ comap z (𝓝 p)) (𝓝[K] p) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_comap.mono_left inf_le_right, hTail.filter_mono inf_le_left⟩
  exact ⟨C, hTo.eventually hNear⟩
end HebbianPCA
end
section
open Filter Set
open scoped BigOperators Matrix Topology
namespace HebbianPCA
variable {k n r d : ℕ}
noncomputable local instance bundledStrictConvergenceMatrixInstance1 {m n : Type*} [Fintype m] [Fintype n] : NormedAddCommGroup (Matrix m n ℝ) := Matrix.normedAddCommGroup
noncomputable local instance bundledStrictConvergenceMatrixInstance2 {m n : Type*} [Fintype m] [Fintype n] : NormedSpace ℝ (Matrix m n ℝ) := Matrix.normedSpace
private theorem strict_slow_energy_continuousOn {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (A : Weight n n) {K : Set (State r n)} (hD : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (strictSlowEnergy τ A) K := by
  obtain ⟨hN, hS, _, _, _, _, _⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  have hKinetic : Continuous (fun p : State r n => Matrix.trace (p.1 * A⁻¹ * p.1ᵀ)) :=
    ((continuous_fst.matrix_mul continuous_const).matrix_mul
      continuous_fst.matrix_transpose).matrix_trace
  have hTrace : Continuous (Matrix.trace : Weight r r → ℝ) := continuous_id.matrix_trace
  change ContinuousOn (fun p : State r n => (1 / 2 : ℝ) * Matrix.trace (p.1 * A⁻¹ * p.1ᵀ) -
      (2 * τ) * Matrix.trace (idealSlowLateral τ p.1 p.2) - (1 - 2 * τ) * Matrix.trace (slowDefectRoot p)) K
  exact ((continuousOn_const.mul hKinetic.continuousOn).sub
    (continuousOn_const.mul (hTrace.comp_continuousOn hN))).sub
      (continuousOn_const.mul (hTrace.comp_continuousOn hS))
private theorem strict_slow_residual_continuousOn {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (A : Weight n n) {K : Set (State r n)} (hD : K ⊆ strictSlowDomain τ c) :
    ContinuousOn (strictSlowResidual τ A) K := by
  obtain ⟨hN, hS, _, hNi, _, _, _⟩ := continuousOn_strictSlow_root_functions hτ hc hD
  have hMul : Continuous (fun p : Weight r r × Weight r n => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hA : Continuous (fun p : State r n => p.1 * A⁻¹) := continuous_fst.matrix_mul continuous_const
  have hGrad : ContinuousOn (fun p => strictSlowGradY A p.1 (idealSlowLateral τ p.1 p.2)) K :=
    hA.continuousOn.sub (hMul.comp_continuousOn' (hNi.prodMk continuous_fst.continuousOn))
  exact Real.continuous_sqrt.comp_continuousOn
    (((continuous_frobenius_sq r n).comp_continuousOn hGrad).add
      ((continuous_frobenius_sq r r).comp_continuousOn (hN.sub hS)))
private theorem strict_slow_residual_nonneg (τ : ℝ) (A : Weight n n) (p : State r n) :
    0 ≤ strictSlowResidual τ A p := Real.sqrt_nonneg _
private theorem entry_norm_le_of_frobenius_sq {a b : ℕ} (X : Weight a b) {B : ℝ}
    (hB : (∑ i, ∑ j, X i j ^ 2) ≤ B) (i : Fin a) (j : Fin b) :
    ‖X i j‖ ≤ Real.sqrt B := by
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((entry_sq_le_frobenius_sq X i j).trans hB)
theorem IsSolution.strict_projected_finite_length {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    let X := fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
    (∃ T : ℝ, MeasureTheory.IntegrableOn (fun t => ‖deriv X t‖) (Ioi T)) ∧
      (∃ p : State r n, Tendsto X atTop (𝓝 p)) ∧
      Tendsto (fun t => strictSlowResidual τ A (X t)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hAlo⟩ := exists_posSemidef_sub_smul_one_of_posDef hA
  obtain ⟨aMax, haMax, hAhi⟩ := fixed_matrix_entry_abs_bound A
  obtain ⟨c, b, K, hc, hb, hKc, hD, hBounds, hKtail⟩ :=
    h.exists_strict_slow_compact hτ hhalf hA hK U V hV hKV hproj
  obtain ⟨B, hB, hRate⟩ := h.eventually_strict_slow_energy_rate hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  let X (t : ℝ) : State r n := (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))
  let H := strictSlowEnergy (r := r) τ A
  let g := strictSlowResidual (r := r) τ A
  let N (t : ℝ) := idealSlowLateral τ (X t).1 (X t).2
  let S (t : ℝ) := slowDefectRoot (X t)
  let E (t : ℝ) := slowFeedforwardError A (X t).1 (Vᵀ * filters (W t) (M t)) (N t)
  let J (t : ℝ) : State r n :=
    (idealSlowFeedforward A (X t).1 (N t) + E t, (4 : ℝ) • (N t * N t - S t * S t))
  let dH (t : ℝ) := strictSlowEnergyRate τ A (X t).1 (E t) (N t) (S t)
  let β : ℝ := (2 * τ)⁻¹
  let ρ := min a (2 * (1 - 2 * τ) * (b + 1)⁻¹)
  let C : ℝ := ((r : ℝ) * n / (4 * a)) * B ^ 2
  let L₀ := max (2 * (n : ℝ) * aMax) (4 * (r : ℝ) * (Real.sqrt b + Real.sqrt b))
  let L := L₀ + B
  have hε : 0 < 1 - 2 * τ := by linarith only [hhalf]
  have hβ : 0 < β := by dsimp [β]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL₀ : 0 ≤ L₀ := (by positivity : 0 ≤ 2 * (n : ℝ) * aMax).trans (le_max_left _ _)
  have hL : 0 ≤ L := add_nonneg hL₀ hB
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hKtail.and hRate)
  have hXK (t : ℝ) (ht : t ∈ Ici t₀) : X t ∈ K := (ht₀ t ht).1
  have hJ (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt X (J t) t := by
    obtain ⟨_, _, hY, hT, _, _⟩ := (ht₀ t ht).2
    exact (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hY i j).prodMk
      (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hT i j)
  have hHd (t : ℝ) (ht : t ∈ Ici t₀) : HasDerivAt (H ∘ X) (dH t) t := (ht₀ t ht).2.2.2.2.2.1
  have hErr (t : ℝ) (ht : t ∈ Ici t₀) (i : Fin r) (j : Fin n) :
      |E t i j| ≤ B * Real.exp (-β * t) := by
    have hE := (ht₀ t ht).2.2.2.2.2.2 i j
    change |E t i j| ≤ B * Real.exp (-(t / (2 * τ))) at hE
    have he : -(t / (2 * τ)) = -β * t := by simp only [β, div_eq_mul_inv]; ring
    rwa [he] at hE
  have hDiss (t : ℝ) (ht : t ∈ Ici t₀) : dH t ≤ -(ρ * (g (X t)) ^ 2) + C * Real.exp (-(2 * β) * t) := by
    have hN : (N t).PosDef := (ht₀ t ht).2.1
    have hS : (S t).PosDef := (ht₀ t ht).2.2.1
    have hTop := lateral_cap_of_frobenius_bound hN (hBounds _ (hXK t ht)).lateral
    have hInv := inverse_floor_of_cap hN (by positivity : 0 < b + 1) hTop
    have hEst := strictSlowEnergyRate_le hε ha hAlo (X t).1 (E t) hN hS hInv (hErr t ht)
    change dH t ≤ -ρ * _ + _ at hEst
    rw [strictSlowResidual_sq]
    have hExp : (Real.exp (-β * t)) ^ 2 = Real.exp (-(2 * β) * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, hExp, ← mul_assoc, neg_mul] at hEst
    exact hEst
  have hSpeed (t : ℝ) (ht : t ∈ Ici t₀) : ‖J t‖ ≤ L * (g (X t) + Real.exp (-β * t)) := by
    obtain hCap := hBounds _ (hXK t ht)
    have hNcap : ∀ i j, ‖N t i j‖ ≤ Real.sqrt b :=
      entry_norm_le_of_frobenius_sq (N t) hCap.lateral
    have hScap : ∀ i j, ‖S t i j‖ ≤ Real.sqrt b :=
      entry_norm_le_of_frobenius_sq (S t) hCap.defectRoot
    have hNorm := strictSlowVelocity_norm_le (strictSlowGradY A (X t).1 (N t)) (E t) A (N t) (S t)
      haMax (mul_nonneg hB (Real.exp_nonneg _))
      (fun i j => by simpa only [Real.norm_eq_abs] using hAhi i j) hNcap hScap
      (fun i j => by simpa only [Real.norm_eq_abs] using hErr t ht i j)
    have hJnorm : ‖J t‖ ≤ L₀ * g (X t) + B * Real.exp (-β * t) := by
      dsimp only [J]
      rw [idealSlowFeedforward_eq_neg_gradient hA]
      exact hNorm
    refine hJnorm.trans ?_
    calc
      _ ≤ L * g (X t) + L * Real.exp (-β * t) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
          (strict_slow_residual_nonneg τ A (X t)))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL₀) (Real.exp_nonneg _))
      _ = _ := by rw [mul_add]
  have hcH : ContinuousOn H K := strict_slow_energy_continuousOn hτ hc A hD
  have hcg : ContinuousOn g K := strict_slow_residual_continuousOn hτ hc A hD
  obtain ⟨pMax, _, hMax⟩ := hKc.exists_isMaxOn ⟨_, hXK t₀ left_mem_Ici⟩ hcg
  let speed := L * (g pMax + Real.exp (-β * t₀))
  have hspeed : 0 ≤ speed := mul_nonneg hL
    (add_nonneg (strict_slow_residual_nonneg τ A pMax) (Real.exp_nonneg _))
  have hLip : LipschitzOnWith ⟨speed, hspeed⟩ X (Ici t₀) := by
    apply (convex_Ici t₀).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hJ t ht).hasDerivWithinAt)
    intro t ht
    change ‖J t‖ ≤ speed
    exact (hSpeed t ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hMax (hXK t ht))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hβ.le)))) hL)
  have hUC : UniformContinuousOn (g ∘ X) (Ici t₀) := by
    rw [Metric.uniformContinuousOn_iff_le]
    intro ε hε
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hKc.uniformContinuousOn_of_continuous hcg) ε hε
    obtain ⟨η, hη, hηX⟩ := Metric.uniformContinuousOn_iff_le.mp hLip.uniformContinuousOn δ hδ
    exact ⟨η, hη, fun t ht u hu htu => hδg _ (hXK t ht) _ (hXK u hu) (hηX t ht u hu htu)⟩
  obtain ⟨⟨t₁, hLen⟩, hLim, hZero⟩ := finiteLength_of_compact_gradient hKc
    (x := X) (z := X) (dx := J) (H := H) (g := g) (b := β) hρ hβ hC hL hXK hcH hcg hUC
    (fun t _ => strict_slow_residual_nonneg τ A (X t)) hJ hHd hDiss hSpeed
    (strictSlow_energy_gap_along_tail hτ hhalf hc hb hA hD hBounds hKtail)
  refine ⟨⟨max t₀ t₁, ?_⟩, hLim, hZero⟩
  apply (hLen.mono_set (Ioi_subset_Ioi (le_max_right t₀ t₁))).congr_fun _ measurableSet_Ioi
  intro t ht
  change ‖J t‖ = ‖deriv X t‖
  rw [(hJ t ((le_max_left t₀ t₁).trans (le_of_lt ht))).deriv]
theorem IsSolution.strict_projected_converges {τ κ : ℝ}
    (hτ : 0 < τ) (hhalf : τ < 1 / 2) (hκ : 0 < κ)
    {A : Weight n n} (hA : A.PosDef) {W : ℝ → Weight k n} {M : ℝ → Weight k k}
    (h : IsSolution τ A W M) {Klimit : Weight k k}
    (hK : Tendsto (scaledInverse τ M) atTop (𝓝 Klimit))
    (hdom : ∀ u, 1 ≤ u → (scaledInverse τ M u - Klimit).PosSemidef)
    (U : Weight k d) (V : Weight k r) (hU : (Klimit - κ • (U * Uᵀ)).PosSemidef)
    (hV : Vᵀ * V = 1) (hKV : Klimit * V = 0) (hproj : U * Uᵀ + V * Vᵀ = 1) :
    ∃ p : State r n,
      Tendsto (fun t => (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t)))) atTop (𝓝 p) ∧
      Tendsto (fun t => strictSlowResidual τ A (Vᵀ * W t, compress V (normalizedDefect τ (W t) (M t))))
        atTop (𝓝 0) := by
  obtain ⟨_, ⟨p, hLim⟩, hZero⟩ :=
    h.strict_projected_finite_length hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
  exact ⟨p, hLim, hZero⟩
end HebbianPCA
end
section
namespace HebbianPCA
theorem strict_principal_limit : StrictTimescaleConvergence := by
  intro n k hk hkn A hA c hc τ hτ hhalf
  obtain ⟨hs,hC⟩ := covariance_sqrt_factor hA.posSemidef
  apply principal_limit_of_classification hτ hhalf.le hkn hA hC hs hc
  intro W M h
  apply h.limit_equilibrium_or_boundary_of_strict_projected_convergence hτ hhalf hA hC hs
  intro r d κ hr hκ Klimit hK hdom U V hU hV hKV hproj
  exact h.strict_projected_converges hτ hhalf hκ hA hK hdom U V hU hV hKV hproj
theorem leaderboardPointConvergence : LeaderboardPointTarget := by
  intro n k hk hkn A hA c hc τ hτ hhalf
  rcases lt_or_eq_of_le hhalf with hlt | rfl
  · exact strict_principal_limit n k hk hkn A hA c hc τ hτ hlt
  · exact endpoint_principal_limit hkn hA hc
end HebbianPCA
end
section
namespace HebbianPCA.Catalogue
open Matrix Filter Topology MeasureTheory
abbrev UT (k : ℕ) : Type := {p : Fin k × Fin k // p.1 ≤ p.2}
def symOf {k : ℕ} (u : UT k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (le_total i j).resolve_left h⟩
noncomputable def topSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ (μ : ℝ) (_ : c < μ), Module.End.eigenspace (Matrix.toLin' A) μ
noncomputable def rhsW {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (2 : ℝ) • (M⁻¹ * W * A - W)
noncomputable def rhsM {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)
def IsSolution {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (Matrix.of (M t)).PosDef ∧
    HasDerivWithinAt W (Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t ∧
    HasDerivWithinAt M (Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t
def Statement : Prop :=
    ∀ n k : ℕ, 1 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c
theorem statement_iff_leaderboardPointTarget : Statement ↔ HebbianPCA.LeaderboardPointTarget := by
  have hspace {n : ℕ} (A : Weight n n) (c : ℝ) :
      topSpace A c = HebbianPCA.topSpace A c := (HebbianPCA.topSpace_eq_iSup A c).symm
  have hsol {n k : ℕ} (τ : ℝ) (A : Weight n n)
      (W : ℝ → Weight k n) (M : ℝ → Weight k k) :
      IsSolution τ A W M ↔ HebbianPCA.IsSolution τ A W M :=
    (HebbianPCA.isSolution_iff_product_derivatives τ A W M).symm
  constructor
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    obtain ⟨Z, hZ, hmain⟩ := h n k hk hkn A hA c (by rw [hspace]; exact hc) τ hτ hhalf
    refine ⟨Z, hZ, ?_⟩
    rintro ⟨W₀, u⟩ hx hu W M hWM hW hM
    obtain ⟨Wst, Mst, hlim, hpos, hW0, hM0, hgram, hspan⟩ :=
      hmain W₀ u hx hu W M ((hsol τ A W M).mpr hWM) hW hM
    exact ⟨(Wst, Mst), ⟨⟨hpos, hW0, hM0⟩, hgram, hspan.trans (hspace A c)⟩, hlim⟩
  · intro h n k hk hkn A hA c hc τ hτ hhalf
    obtain ⟨Z, hZ, hmain⟩ := h n k hk hkn A hA c (by rw [← hspace]; exact hc) τ hτ hhalf
    refine ⟨Z, hZ, ?_⟩
    intro W₀ u hx hu W M hWM hW hM
    obtain ⟨⟨Wst, Mst⟩, ⟨⟨hpos, hW0, hM0⟩, hgram, hspan⟩, hlim⟩ :=
      hmain (W₀, u) hx hu W M ((hsol τ A W M).mp hWM) hW hM
    exact ⟨Wst, Mst, hlim, hpos, hW0, hM0, hgram, hspan.trans (hspace A c).symm⟩
end HebbianPCA.Catalogue
end

theorem OMA.solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := by
  exact HebbianPCA.Catalogue.statement_iff_leaderboardPointTarget.mpr
    HebbianPCA.leaderboardPointConvergence
