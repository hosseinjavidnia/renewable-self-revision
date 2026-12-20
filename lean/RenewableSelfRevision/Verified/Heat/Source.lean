import RenewableSelfRevision.HistoricalFieldClosure.Background
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Identification of the fixed point with the absolutely convergent
heat-source integral in section 63, including its generator equation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Heat
open MeasureTheory Filter Set Topology Real

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : Heat K)

theorem forced_integrable {β : ℝ} (hb : 0 < β) (g : Profile K) :
    IntegrableOn (fun s => P.damp β s g) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).mul_const ‖g‖).mono'
    (P.damp_cont β g).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [damp,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (P.norm_le (le_of_lt hs) g) (exp_pos _).le

def integrated (β : ℝ) (g : Profile K) := ∫ s in Ioi (0 : ℝ), P.damp β s g

theorem forced_limit {β : ℝ} (hb : 0 < β) (g : Profile K) :
    Tendsto (fun t => P.flow β g t 0) atTop (𝓝 (P.integrated β g)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (P.forced_integrable hb g)
    (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
  simpa only [integrated,flow,map_zero,zero_add,id_eq] using ht

theorem forced_steady {β : ℝ} (hb : 0 < β) (g : Profile K) :
    ∀ t ≥ 0, P.flow β g t (P.integrated β g) = P.integrated β g := by
  obtain ⟨y,hy,_⟩ := P.steady β g hb
  have cv : Tendsto (fun t : ℝ => exp (-β*t)*‖(0:Profile K)-y‖) atTop (𝓝 0) := by
    have e := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hb)).mul_const ‖(0:Profile K)-y‖
    simpa [Function.comp_def, neg_mul] using e
  have hz : Tendsto (fun t => ‖P.flow β g t 0 - y‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cv
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := P.stability β g ht 0 y
    rwa [hy t ht] at h
  have hlim : Tendsto (fun t => P.flow β g t 0) atTop (𝓝 y) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hz).add
      (tendsto_const_nhds (x:=y))
  rw [tendsto_nhds_unique (P.forced_limit hb g) hlim]
  exact hy

theorem forced_resolvent {β : ℝ} (hb : 0 < β) (g f : Profile K) :
    P.Generator f (β • f - g) ↔ f = P.integrated β g := by
  rw [P.resolvent]
  exact ⟨fun h => (P.steady β g hb).unique h (P.forced_steady hb g),
    fun h => h.symm ▸ P.forced_steady hb g⟩

theorem forced_tail {β : ℝ} (hb : 0 < β) (g : Profile K) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ s in (0:ℝ)..t, P.damp β s g) - P.integrated β g‖ ≤
      exp (-β*t)*‖P.integrated β g‖ := by
  have e := P.stability β g ht 0 (P.integrated β g)
  rw [P.forced_steady hb g t ht] at e
  simpa [flow] using e

end RenewableSelfRevision.HistoricalFieldClosure.Heat

