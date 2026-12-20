import RenewableSelfRevision.JumpAudit.Excursions
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Excursions
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b d M : ℝ} (E : Excursions μ b d)

theorem absorption :
    μ.real (⋃ n, E.win n) + μ.real (⋃ n, E.lose n) = 1 ∧
    max b (b/(b+d)) ≤ μ.real (⋃ n, E.win n) := by
  obtain ⟨hw,hb⟩ := E.outcomes E.win_seen (fun _ => subset_union_left)
  obtain ⟨hl,hd⟩ := E.outcomes E.lose_seen (fun _ => subset_union_right)
  have hs := E.total.1
  have hn := (summable_nat_add_iff 1).mpr hs
  have hu : μ.real (⋃ n, E.win n) + μ.real (⋃ n, E.lose n) = 1 := by
    rw [hb,hd,←hw.tsum_add hl, tsum_congr E.account,hs.tsum_sub hn]
    linarith [hs.tsum_eq_zero_add,E.one]
  have hw' : 0 ≤ d := by
    have hh := measureReal_nonneg.trans (E.failure 0)
    simpa [E.init] using hh
  refine ⟨hu, assemblyLower E.positive hw' hu ?_ ?_ E.total.2.1⟩
  · rw [hb, ← hs.tsum_mul_left]
    exact (hs.mul_left b).tsum_le_tsum E.success hw
  rw [hd, ← hs.tsum_mul_left]
  exact hl.tsum_le_tsum E.failure (hs.mul_left d)

include E in
theorem time {τ : Ω → ℝ≥0∞} {H : ℕ → Ω → ℝ≥0∞} (hm : 0 ≤ M)
    (ht : ∀ i, AEMeasurable (H i) μ)
    (h : ∀ n, (∫⁻ w, H n w ∂μ) ≤ ENNReal.ofReal (M * E.mass n))
    (he : ∀ᵐ w ∂μ, τ w = ∑' n, H n w) :
    (∫⁻ w, τ w ∂μ) ≤ ENNReal.ofReal (M/b) := by
  have hs := E.total.1
  rw [lintegral_congr_ae he,lintegral_tsum ht]
  apply le_trans (ENNReal.tsum_le_tsum h)
  rw [←ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg hm (show 0 ≤ E.mass n from measureReal_nonneg)) (hs.mul_left M),
    hs.tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left E.total.2.2 hm).trans_eq
    (by rw [mul_one_div]))

theorem stops : μ (⋂ n, E.start n) = 0 := by
  have hh : μ.real (⋂ n, E.start n) ≤ 0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds E.total.1.tendsto_atTop_zero
    (fun n => measureReal_mono (iInter_subset E.start n))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hh measureReal_nonneg)

end Excursions
end RenewableSelfRevision.JumpAudit
