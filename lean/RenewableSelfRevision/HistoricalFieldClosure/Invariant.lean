import RenewableSelfRevision.HistoricalFieldClosure.Channels

/-! Every finite jump-count sector preserves eventwise trajectory bounds.
No measurability constraint is needed for the inductive reachability predicate itself. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem first_comparison (x : H) (t : ℝ) {f g : H → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ u ∈ Ioc (L.now x) t, ∀ᵐ y ∂L.mark (L.advance x u), f y ≤ g y) :
    (∫⁻ y, f y ∂L.first t x) ≤ ∫⁻ y, g y ∂L.first t x := by
  rw [L.first_test _ _ hf,L.first_test _ _ hg]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_le_mul' le_rfl (lintegral_mono_ae (h u hu))

theorem invariant (Q : H → Prop)
    (flow : ∀ x u, Q x → L.now x ≤ u → Q (L.advance x u))
    (keep : ∀ x, Q x → ∀ᵐ y ∂L.mark x, Q y)
    (x : H) (t : ℝ) (hx : Q x) (ht : L.now x ≤ t) {f g : H → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ y, Q y → L.now y = t → f y ≤ g y) :
    (∫⁻ y, f y ∂L.total t x) ≤ ∫⁻ y, g y ∂L.total t x := by
  rw [total,Kernel.sum_apply,lintegral_sum_measure,lintegral_sum_measure]
  apply ENNReal.tsum_le_tsum
  intro n
  induction n generalizing x with
  | zero =>
    simp only [sector,iter,Kernel.comp_id]
    rw [L.silent_test _ _ hf,L.silent_test _ _ hg]
    exact mul_le_mul' le_rfl (h _ (flow _ _ hx ht) (L.clock _ _ ht))
  | succ n ih =>
    rw [L.sector_succ,Kernel.lintegral_comp _ _ _ hf,Kernel.lintegral_comp _ _ _ hg]
    refine L.first_comparison _ _ hf.lintegral_kernel hg.lintegral_kernel ?_
    intro u hu
    filter_upwards [keep _ (flow _ _ hx hu.1.le),L.mark_time (L.advance x u)] with y hy he
    exact ih _ hy (by rw [he,L.clock _ _ hu.1.le]; exact hu.2)

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
