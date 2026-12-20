import RenewableSelfRevision.EntranceAudit.Exponential
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Kernel
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {l : ℝ}

theorem resolvent (hl : 0 < l) (hn : ∀ᵐ s ∂ν, 0 ≤ s)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ M)
    {a : ℝ} (hd : ∀ t, 0 ≤ t → f t + ν.real (Iic t) =
       a + untilTime timeLaw (fun s => l * f s) t) :
    a = ∫ s, discount l s ∂ν := by
  have hp : ∀ᵐ t ∂timeLaw, 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => le_of_lt h)
  have he : Integrable (fun s => density l s * f s) timeLaw := by
    refine ((integrable hl).norm.mul_const M).mono'
      (by unfold density; exact (measurable_const.mul
        (measurable_const.mul measurable_id).exp |>.mul hf).aestronglyMeasurable) ?_
    filter_upwards [hp] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  have heq : (fun s => discount l s * (l * f s)) = (fun s => density l s * f s) :=
    funext fun _ => by unfold discount density; ring
  obtain ⟨hg,hi⟩ := convolution hl hp (measurable_const (a:=l) |>.mul hf)
    (by rwa [heq])
  rw [heq] at hi
  have hν : Integrable (fun s => discount l s * (1:ℝ)) ν := by
    simp only [mul_one]
    refine (integrable_const (1:ℝ)).mono' (by unfold discount;fun_prop) ?_
    filter_upwards [hn] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ discount l s from (Real.exp_pos _).le)]
    exact discountSmall hl.le hs
  obtain ⟨hc,hm⟩ := convolution hl hn measurable_const hν
  have hu (t : ℝ) : untilTime ν (fun _ => 1) t = ν.real (Iic t) := by
    simp [untilTime]
  simp only [hu,mul_one] at hm hc
  have hh : (∫ t, density l t*f t + density l t*ν.real (Iic t) ∂timeLaw) =
      ∫ t, density l t*a + density l t*untilTime timeLaw (fun s => l*f s) t ∂timeLaw := by
    refine integral_congr_ae (hp.mono fun t ht => ?_)
    dsimp only
    rw [← mul_add,← mul_add,hd t ht]
  rw [integral_add he hc, integral_add ((integrable hl).mul_const a) hg, integral_mul_const,
    unit hl, one_mul,hi,hm] at hh
  linarith

theorem conditional (hn : ∀ᵐ s ∂ν, 0 ≤ s) (hν : 0 < ν univ) :
    Tendsto (fun u : ℝ => ENNReal.ofReal
      ((ν.real univ - ∫ t, discount u t ∂ν)/(u * ν.real univ))) (𝓝[>] 0)
      (𝓝 ((∫⁻ s, ENNReal.ofReal s ∂ν) / ν univ)) := by
  have hp : 0 < ν.real univ := ENNReal.toReal_pos hν.ne' (measure_ne_top _ _)
  convert ENNReal.Tendsto.div_const (laplaceDelay hn) (Or.inr hν.ne') using 1
  ext u : 1
  rw [←div_div,ENNReal.ofReal_div_of_pos hp,measureReal_def, ENNReal.ofReal_toReal
    (measure_ne_top ν univ)]

end Kernel
end RenewableSelfRevision.EntranceAudit
