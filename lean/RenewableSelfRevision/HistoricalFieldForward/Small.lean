import RenewableSelfRevision.HistoricalFieldForward.Mark

/-! Right-hand first-order limits on a vanishing holding interval. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

theorem average {f : ℝ → ℝ → ℂ} {d : ℂ} {B : ℝ}
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t s, ‖f t s‖ ≤ B)
    (ht : ∀ u ∈ Ioc (0:ℝ) 1, Tendsto (fun t => f t (t*u)) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun t : ℝ => t⁻¹ • (∫ s in Ioc 0 t, f t s)) (𝓝[>] 0) (𝓝 d) := by
  let G (t u : ℝ) := f t (t*u)
  have he : Tendsto (fun t => ∫ u in Ioc 0 1, G t u) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have e : (∫ _ in Ioc (0:ℝ) 1, d) = d := by simp
    rw [← e]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun t => ((hm t).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun u => hb t _)
      (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono ht)
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : (0:ℝ) < t := ht
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (f t) hp.ne',mul_zero,mul_one,
    intervalIntegral.integral_of_le hp.le]

namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

variable [TopologicalSpace H]

theorem short (h : L.Regular) {f : H → ℂ} (hf : Test f) (hc : Continuous f)
    {z : ℝ → H} {y : H} (hz : Tendsto z (𝓝[>] 0) (𝓝 y))
    (hs : ∀ᶠ t in 𝓝[>] 0, L.now (z t) ≤ t) (hy : L.now y = 0) :
    Tendsto (fun t => eval L f t (z t)) (𝓝[>] 0) (𝓝 (f y)) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (hc.comp h.flow).continuousAt.tendsto.comp (hz.prodMk_nhds ht)
  have e : f (L.advance y 0) = f y := by rw [← hy,L.start]
  change Tendsto (fun t => f (L.advance (z t) t)) _ (𝓝 (f (L.advance y 0))) at he
  rw [e] at he
  have hd : Tendsto (fun t => eval L f t (z t) - f (L.advance (z t) t)) (𝓝[>] 0) (𝓝 0) := by
    have hu := ((ht.sub (h.now.continuousAt.tendsto.comp hz)).const_mul L.B).const_mul 2
    rw [hy,sub_self,mul_zero,mul_zero] at hu
    exact squeeze_zero_norm' (hs.mono fun t ht => bound L _ ht hf) hu
  simpa only [sub_add_cancel,zero_add] using hd.add he

end Hold

end RenewableSelfRevision.HistoricalFieldForward
