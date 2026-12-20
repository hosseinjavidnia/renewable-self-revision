import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-dimensional log-concavity under integration

This is a proof by inverse cumulative transport for positive continuous functions.
It only uses finite-interval quantiles, followed by exhaustion of the real line.
-/

namespace RenewableSelfRevision.LogConcave
open Set Filter Topology MeasureTheory

section Quantile

variable {l r : ℝ} {f : ℝ → ℝ}

/-- The inverse of a strictly increasing primitive normalized at the two endpoints.
The derivative assertion includes the endpoints because the primitive is defined on ℝ. -/
theorem inverse_primitive {F : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (f t) t)
    (hp : ∀ t, 0 < f t) (hl : F l = 0) (hr : F r = 1) :
    ∃ Q : ℝ → ℝ, Q 0 = l ∧ Q 1 = r ∧
       ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (f (Q t))⁻¹ t := by
  have hm := strictMono_of_hasDerivAt_pos hd hp
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he := hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected
  let Q := Function.invFun F
  have hQ : Function.LeftInverse Q F := Function.leftInverse_invFun hm.injective
  refine ⟨Q, hl ▸ hQ l, hr ▸ hQ r, fun t ht => ?_⟩
  have hlow : F (l - 1) < t := (hm (sub_one_lt l)).trans_le (hl ▸ ht.1)
  have hhigh : t < F (r + 1) := (show t ≤ F r by rw [hr]; exact ht.2).trans_lt (hm (lt_add_one r))
  have hlr : l - 1 ≤ r + 1 := (hm.lt_iff_lt.mp (hlow.trans hhigh)).le
  have hinv : ∀ᶠ u in 𝓝 t, F (Q u) = u := by
    filter_upwards [Ioo_mem_nhds hlow hhigh] with u hu
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc hlr hc.continuousOn ⟨hu.1.le, hu.2.le⟩
    exact Function.invFun_eq ⟨v, hv⟩
  have hcont : ContinuousAt Q t := by
    rw [ContinuousAt, he.tendsto_nhds_iff, hinv.self_of_nhds]
    exact tendsto_id.congr' (hinv.mono fun _ h => h.symm)
  exact HasDerivAt.of_local_left_inverse hcont (hd _) (hp _).ne' hinv

/-- Finite interval masses of a positive continuous density are positive. -/
theorem interval_mass_pos (h : l < r) (hf : Continuous f) (hp : ∀ t, 0 < f t) :
    0 < ∫ t in l..r, f t := by
  have hm := strictMono_of_hasDerivAt_pos
    (fun t => (hf.integral_hasStrictDerivAt l t).hasDerivAt) hp
  simpa using hm h

theorem quantile (h : l < r) (hf : Continuous f) (hp : ∀ t, 0 < f t) :
    ∃ Q : ℝ → ℝ, Q 0 = l ∧ Q 1 = r ∧
       ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q ((∫ s in l..r, f s) / f (Q t)) t := by
  let m := ∫ t in l..r, f t
  have hm : 0 < m := interval_mass_pos h hf hp
  let F (t : ℝ) := (∫ s in l..t, f s) / m
  have hd (t : ℝ) : HasDerivAt F (f t / m) t :=
    (hf.integral_hasStrictDerivAt l t).hasDerivAt.div_const m
  obtain ⟨Q, hl, hr, hq⟩ := inverse_primitive hd (fun t => div_pos (hp t) hm)
    (l := l) (r := r) (by simp [F]) (div_self hm.ne')
  exact ⟨Q, hl, hr, fun t ht => by simpa only [inv_div] using hq t ht⟩

end Quantile


section Comparison

variable {α β : ℝ}

/-- The transport Jacobian estimate follows directly from log u ≤ u - 1. -/
theorem derivative_bound {A B f g h : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hab : α + β = 1) (hlog : α * Real.log f + β * Real.log g ≤ Real.log h) :
    Real.exp (α * Real.log A + β * Real.log B) ≤ h * (α * (A / f) + β * (B / g)) := by
  let C := Real.exp (α * Real.log A + β * Real.log B)
  have hc : 0 < C := Real.exp_pos _
  let u := h * (A / f) / C
  let v := h * (B / g) / C
  have hu : 0 < u := div_pos (mul_pos hh (div_pos hA hf)) hc
  have hv : 0 < v := div_pos (mul_pos hh (div_pos hB hg)) hc
  have hlu : Real.log u = Real.log h + (Real.log A - Real.log f) - Real.log C := by
    rw [show u = _ from rfl, Real.log_div (mul_pos hh (div_pos hA hf)).ne' hc.ne',
      Real.log_mul hh.ne' (div_pos hA hf).ne', Real.log_div hA.ne' hf.ne']
  have hlv : Real.log v = Real.log h + (Real.log B - Real.log g) - Real.log C := by
    rw [show v = _ from rfl, Real.log_div (mul_pos hh (div_pos hB hg)).ne' hc.ne',
      Real.log_mul hh.ne' (div_pos hB hg).ne', Real.log_div hB.ne' hg.ne']
  have hlc : Real.log C = α * Real.log A + β * Real.log B := Real.log_exp _
  have hmid : 0 ≤ α * Real.log u + β * Real.log v := by
    rw [hlu, hlv]
    linarith [congrArg (fun t => t * Real.log h) hab,
      congrArg (fun t => t * Real.log C) hab]
  have hsum : 1 ≤ α * u + β * v := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) ha,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hb]
  have he : α * u + β * v = h * (α * (A / f) + β * (B / g)) / C := by
    unfold u v
    ring
  rw [he, le_div_iff₀ hc, one_mul] at hsum
  exact hsum

end Comparison


section Inequality

variable {α β l r : ℝ} {f g h : ℝ → ℝ}

/-- The one-dimensional Prékopa–Leindler inequality on a common compact interval for
positive continuous functions. Matched quantiles are differentiated on [0,1]. -/
theorem interval_prekopa (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1)
    (hlr : l < r) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf₀ : ∀ t, 0 < f t) (hg₀ : ∀ t, 0 < g t) (hh₀ : ∀ t, 0 < h t)
    (hmix : ∀ x y, α * Real.log (f x) + β * Real.log (g y) ≤ Real.log (h (α*x + β*y))) :
    α * Real.log (∫ t in l..r, f t) + β * Real.log (∫ t in l..r, g t) ≤
      Real.log (∫ t in l..r, h t) := by
  obtain ⟨X, hx₀, hx₁, hX⟩ := quantile hlr hf hf₀
  obtain ⟨Y, hy₀, hy₁, hY⟩ := quantile hlr hg hg₀
  let A := ∫ t in l..r, f t
  let B := ∫ t in l..r, g t
  let C := Real.exp (α * Real.log A + β * Real.log B)
  let W (t : ℝ) := α * X t + β * Y t
  let P (t : ℝ) := (∫ s in l..W t, h s) - C * t
  let p (t : ℝ) := h (W t) * (α * (A / f (X t)) + β * (B / g (Y t))) - C
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt P (p t) t := by
    have hw : HasDerivAt W (α * (A / f (X t)) + β * (B / g (Y t))) t :=
      ((hX t ht).const_mul α).add ((hY t ht).const_mul β)
    have hct : HasDerivAt (fun s => C * s) C t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul C
    exact ((hh.integral_hasStrictDerivAt l (W t)).hasDerivAt.comp t hw).sub hct
  have hp (t : ℝ) : 0 ≤ p t :=
    sub_nonneg.mpr (derivative_bound (interval_mass_pos hlr hf hf₀)
      (interval_mass_pos hlr hg hg₀) (hf₀ _) (hg₀ _) (hh₀ _) ha hb hab (hmix _ _))
  have hmono : MonotoneOn P (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t _ => hp t)
  have he := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hw₀ : W 0 = l := by simp [W, hx₀, hy₀, ← add_mul, hab]
  have hw₁ : W 1 = r := by simp [W, hx₁, hy₁, ← add_mul, hab]
  have hC : C ≤ ∫ t in l..r, h t := by
    simpa [P, hw₀, hw₁, sub_nonneg] using he
  exact (Real.le_log_iff_exp_le (interval_mass_pos hlr hh hh₀)).mpr hC

theorem integral_pos {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hp : ∀ t, 0 < f t) : 0 < ∫ t, f t :=
  MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hc hi (fun t => (hp t).le) (hp 0).ne'

theorem log_interval_limit (hc : Continuous f) (hi : Integrable f) (hp : ∀ t, 0 < f t) :
    Tendsto (fun u : ℝ => Real.log (∫ t in -u..u, f t)) atTop (𝓝 (Real.log (∫ t, f t))) :=
  (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).log
    (integral_pos hc hi hp).ne'

/-- The full real line version used for successive Gaussian integrations. -/
theorem continuous_prekopa (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hf₀ : ∀ t, 0 < f t) (hg₀ : ∀ t, 0 < g t) (hh₀ : ∀ t, 0 < h t)
    (hmix : ∀ x y, α * Real.log (f x) + β * Real.log (g y) ≤ Real.log (h (α*x + β*y))) :
    α * Real.log (∫ t, f t) + β * Real.log (∫ t, g t) ≤ Real.log (∫ t, h t) := by
  refine le_of_tendsto_of_tendsto
    (((log_interval_limit hf hfi hf₀).const_mul α).add
      ((log_interval_limit hg hgi hg₀).const_mul β)) (log_interval_limit hh hhi hh₀) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact interval_prekopa ha hb hab (by linarith : -u < u) hf hg hh hf₀ hg₀ hh₀ hmix

end Inequality

end RenewableSelfRevision.LogConcave
