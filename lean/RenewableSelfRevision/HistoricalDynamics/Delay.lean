import RenewableSelfRevision.HistoricalDynamics.Laplace

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Set Filter Topology MeasureTheory ProbabilityTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def discount (u t : ℝ) := Real.exp (-u*t)

theorem discountSmall {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : discount u t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ht)

theorem laplaceMass (hm : ∀ᵐ t ∂μ, 0 ≤ t) :
    Tendsto (fun u : ℝ => ∫ t, discount u t ∂μ) (𝓝[>] 0) (𝓝 (μ.real Set.univ)) := by
  have he : μ.real Set.univ = ∫ _ : ℝ, (1:ℝ) ∂μ := by simp
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall (fun _ => by unfold discount; fun_prop)) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [hm] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < discount u t from Real.exp_pos _)]
    exact discountSmall (le_of_lt hu) ht
  · refine Eventually.of_forall (fun t => ?_)
    have hc : Continuous (fun u => discount u t) := by unfold discount; fun_prop
    simpa [discount] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

def waitSlope (u t : ℝ) := (1-discount u t)/u

theorem waitUpper {u : ℝ} (hu : 0 < u) (t : ℝ) : waitSlope u t ≤ t := by
  rw [waitSlope,div_le_iff₀ hu,discount]
  linarith [Real.add_one_le_exp (-u*t)]

theorem waitLimit (t : ℝ) : Tendsto (fun u => waitSlope u t) (𝓝[>] 0) (𝓝 t) := by
  have h : Continuous (fun u => t * discount u t) := by unfold discount; fun_prop
  have ht : Tendsto (fun u => t * discount u t) (𝓝[>] 0) (𝓝 t) := by
    simpa [discount] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [waitSlope,le_div_iff₀ (show 0 < u from hu),discount]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u*t)) (Real.exp_pos (-u*t)).le
    rw [← Real.exp_add,show u*t + -u*t = 0 by ring,Real.exp_zero] at he
    linarith
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact waitUpper hu t

theorem waitIntegral (hm : ∀ᵐ t ∂μ, 0 ≤ t) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal ((μ.real Set.univ - ∫ t, discount u t ∂μ)/u) =
      ∫⁻ t, ENNReal.ofReal (waitSlope u t) ∂μ := by
  have hi : Integrable (discount u) μ := by
    refine (integrable_const (1:ℝ)).mono' (by unfold discount; fun_prop) ?_
    filter_upwards [hm] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < discount u t from Real.exp_pos _)]
    exact discountSmall hu.le ht
  have hh : Integrable (waitSlope u) μ := ((integrable_const (1:ℝ)).sub hi).div_const u
  have he : 0 ≤ᶠ[ae μ] waitSlope u := by
    filter_upwards [hm] with t ht
    exact div_nonneg (sub_nonneg.mpr (discountSmall hu.le ht)) hu.le
  rw [← ofReal_integral_eq_lintegral_ofReal hh he]
  simp [waitSlope,integral_div,integral_sub (integrable_const _) hi]

theorem laplaceDelay (hm : ∀ᵐ t ∂μ, 0 ≤ t) :
    Tendsto (fun u : ℝ => ENNReal.ofReal ((μ.real Set.univ - ∫ t, discount u t ∂μ)/u))
      (𝓝[>] 0) (𝓝 (∫⁻ t, ENNReal.ofReal t ∂μ)) := by
  suffices hh : Tendsto (fun u : ℝ => ∫⁻ t, ENNReal.ofReal (waitSlope u t) ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ t, ENNReal.ofReal t ∂μ)) from
    hh.congr' (eventually_mem_nhdsWithin.mono (fun _ hu => (waitIntegral hm hu).symm))
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans ?_ (lintegral_liminf_le (μ := μ)
      (f := fun n t => ENNReal.ofReal (waitSlope (x n) t))
      (fun _ => by unfold waitSlope discount; fun_prop))
    exact lintegral_mono (fun t => (ENNReal.tendsto_ofReal ((waitLimit t).comp hx)).liminf_eq.ge)
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn
    exact lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (waitUpper hn t))

end RenewableSelfRevision.HistoricalDynamics
