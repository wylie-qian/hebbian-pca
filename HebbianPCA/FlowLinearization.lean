import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential

open Set

namespace HebbianPCA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two nonlinear trajectories compared with the linear evolution of their initial
difference. The same remainder estimate applies to every pair in the region. -/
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

/-- Propagate strict differentiability of an autonomous vector field to a fixed
time. The trapping hypothesis expresses uniform continuity of the trajectories
at the stationary trajectory on the given finite interval. -/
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

/-- At a stationary trajectory of a jointly continuous local flow the strict
derivative of its time-`T` map is the operator exponential of the Jacobian. -/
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

/-- A real eigenvector of a Jacobian is an eigenvector of the linearized
time map with the exponential multiplier. -/
theorem exp_apply_eigenvector [CompleteSpace E] (D : E →L[ℝ] E) {c : ℝ} {v : E}
    (hv : D v = c • v) (t : ℝ) :
    NormedSpace.exp ℝ (t • D) v = Real.exp (t*c) • v := by
  have pow_apply (n : ℕ) : ((t • D)^n) v = ((t*c)^n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih]
      simp only [ContinuousLinearMap.smul_apply, map_smul, hv, smul_smul, pow_succ]
  have hop := (ContinuousLinearMap.apply ℝ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • D))
  have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t*c)).smul_const v
  rw [Real.exp_eq_exp_ℝ]
  apply HasSum.unique _ hscalar
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, pow_apply,
    smul_smul, smul_eq_mul] using hop

end HebbianPCA
