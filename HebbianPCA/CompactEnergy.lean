import HebbianPCA.FiniteLength
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter Set
open scoped Topology

namespace HebbianPCA

/-- An exponentially perturbed energy inequality on a tail gives both an
energy limit and vanishing residual. Uniform continuity of the residual
is sufficient; no derivative of the residual is required. -/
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

/-- Compactness promotes local gradient inequalities at the cluster points
to one uniform inequality on the full tail. -/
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

/-- Close the energy argument on a compact set of states. The observable
trajectory `x` may be a projection of the compact state `z`, so its speed
estimate need not differentiate auxiliary matrix square roots. -/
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

/-- For a compact state trajectory the speed bound itself implies uniform
continuity of the residual on the tail. The limiting point is critical. -/
theorem critical_limit_of_compact_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsCompact K) {x dx : ℝ → E} {H g : E → ℝ}
    {J : ℝ → ℝ} {T a b C L : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hx : ∀ t ∈ Ici T, x t ∈ K) (hcH : ContinuousOn H K) (hcg : ContinuousOn g K)
    (hpos : ∀ t ∈ Ici T, 0 ≤ g (x t)) (hd : ∀ t ∈ Ici T, HasDerivAt x (dx t) t)
    (he : ∀ t ∈ Ici T, HasDerivAt (H ∘ x) (J t) t)
    (hdis : ∀ t ∈ Ici T, J t ≤ -(a * g (x t)^2) + C * Real.exp (-(2*b)*t))
    (hspeed : ∀ t ∈ Ici T, ‖dx t‖ ≤ L * (g (x t) + Real.exp (-b*t)))
    (hgap : ∀ p ∈ K, g p = 0 → ∃ c : ℝ, ∀ᶠ t in atTop ⊓ comap x (𝓝 p),
      |H (x t) - H p| ≤ c * (g (x t))^2) :
    ∃ p ∈ K, g p = 0 ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨m,hm,hmx⟩ := hK.exists_isMaxOn ⟨_,hx T left_mem_Ici⟩ hcg
  let R := L*(|g m|+Real.exp (-b*T))
  have hR : 0 ≤ R := mul_nonneg hL (add_nonneg (abs_nonneg _) (Real.exp_nonneg _))
  have hLip : LipschitzOnWith ⟨R,hR⟩ x (Ici T) := by
    apply (convex_Ici T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
    intro t ht
    change ‖dx t‖ ≤ R
    exact (hspeed t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
      ((hmx (hx t ht)).trans (le_abs_self _)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb.le)))) hL)
  have huc : UniformContinuousOn (g ∘ x) (Ici T) := by
    rw [Metric.uniformContinuousOn_iff_le]
    intro ε hε
    obtain ⟨δ,hδ,hgδ⟩ := Metric.uniformContinuousOn_iff_le.mp (hK.uniformContinuousOn_of_continuous hcg) ε hε
    obtain ⟨η,hη,hxη⟩ := Metric.uniformContinuousOn_iff_le.mp hLip.uniformContinuousOn δ hδ
    exact ⟨η,hη,fun t ht u hu htu => hgδ _ (hx t ht) _ (hx u hu) (hxη t ht u hu htu)⟩
  obtain ⟨_,⟨p,hp⟩,hzero⟩ := finiteLength_of_compact_gradient hK ha hb hC hL hx hcH hcg
    huc hpos hd he hdis hspeed hgap
  have htail := (eventually_ge_atTop T).mono hx
  have hpk := hK.isClosed.mem_of_tendsto hp htail
  exact ⟨p,hpk,tendsto_nhds_unique ((hcg p hpk).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp,htail⟩)) hzero,hp⟩

end HebbianPCA
