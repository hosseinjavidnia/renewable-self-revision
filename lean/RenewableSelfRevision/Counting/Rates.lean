import RenewableSelfRevision.Counting.Checkpoints

/-! Conditional product bounds omit no reachable histories, but need
no assumptions at endpoints that have zero conditional probability. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (K : ℕ → Kernel S S) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)
variable {μ K X alive} (h : Restart μ K X alive)
include h

theorem upper (p : ℕ → ℝ≥0∞)
    (hp : ∀ i, ∀ᵐ ω ∂μ.restrict (alive i), K i (X i ω) univ ≤ p i)
    (n : ℕ) :
    μ (alive n) ≤ (∏ i ∈ Finset.range n, p i) * μ univ := by
  induction n with
  | zero => simp [h.start]
  | succ n ih =>
    have he := h.transition n MeasurableSet.univ MeasurableSet.univ
    rw [preimage_univ,preimage_univ,univ_inter,inter_univ,inter_univ] at he
    rw [he,Finset.prod_range_succ,mul_comm _ (p n),mul_assoc]
    refine le_trans (lintegral_mono_ae (hp n)) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact mul_le_mul' le_rfl ih

theorem compulsory [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hp : ∀ i, ∀ᵐ ω ∂μ.restrict (alive i), K i (X i ω) univ ≤ ENNReal.ofReal q) :
    (∀ n, μ (alive n) ≤ ENNReal.ofReal (q^n)) ∧ μ (⋂ n, alive n) = 0 := by
  have hb (n) : μ (alive n) ≤ ENNReal.ofReal (q^n) := by
    simpa [ENNReal.ofReal_pow hq] using upper h (fun _ => ENNReal.ofReal q) hp n
  refine ⟨hb,le_antisymm ?_ bot_le⟩
  have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl)
  rw [ENNReal.ofReal_zero] at ht
  exact ge_of_tendsto' ht fun n => (measure_mono (iInter_subset _ n)).trans (hb n)

theorem one_date (n : ℕ) {c : S → ℝ≥0∞} (hc : Measurable c)
    {E : Set Ω} (ht : μ (E ∩ alive n) = ∫⁻ ω in alive n, c (X n ω) ∂μ) :
    μ (E ∩ alive n) = ∫⁻ s, c s ∂product K (μ.map (X 0)) n := by
  rw [ht,← h.endpoints,endLaw,lintegral_map hc (h.state _)]

end RenewableSelfRevision.Counting
