import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite length from the corrected dissipation and gradient bounds. -/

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

/-- A positive corrected energy tending to zero gives finite length and convergence of the curve.
The power bound is the trajectory estimate obtained from a Łojasiewicz gradient inequality and the
perturbation bound. The lemma takes that estimate as a hypothesis. -/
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

/-- An exponentially small defect in the energy inequality can be absorbed into a positive
corrected energy. The energy limit and the uniform gradient inequality are hypotheses here. -/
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
