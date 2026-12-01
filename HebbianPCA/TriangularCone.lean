import HebbianPCA.ConeEscape
import HebbianPCA.BoundarySpectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace HebbianPCA

variable {C S U : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

/-- For a triangular time derivative whose parameter coordinate stays fixed,
rescale that coordinate to suppress the off-diagonal coupling. This provides
the linear cone estimates both for nonsemisimple zero modes and for stationary
parameter directions. -/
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

/-- For a generator that is diagonal on the kernel of a frozen coordinate,
every positive time map admits the cone gap if all unstable rates are positive
and all remaining diagonal rates are nonpositive. -/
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
