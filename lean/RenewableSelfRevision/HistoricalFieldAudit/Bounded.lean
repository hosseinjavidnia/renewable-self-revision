import RenewableSelfRevision.HistoricalFieldAudit.Setwise

/-! Promotion from sets to bounded tests, including truncations of unbounded moments. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]

def Test (f : E → ℝ) (M : ℝ := 1) := Measurable f ∧ ∀ x, f x ∈ Icc 0 M

variable {M : ℝ} {f : E → ℝ}

theorem Test.int (h : Test f M) (μ : Measure E) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const M).mono' h.1.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h.2 x).1]; exact (h.2 x).2)

theorem Test.bounds (h : Test f M) (μ : Measure E) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) ∈ Icc 0 M :=
  ⟨integral_nonneg (fun x => (h.2 x).1), by
    simpa using integral_mono (h.int μ) (integrable_const M) (fun x => (h.2 x).2)⟩

theorem Test.ind {s : Set E} (hs : MeasurableSet s) : Test (s.indicator (1 : E → ℝ)) :=
  ⟨measurable_const.indicator hs,fun x => by by_cases hx : x ∈ s <;> simp [hx]⟩

theorem Test.layer (h : Test f M) (μ : Measure E) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) = ∫ t in Ioc (0:ℝ) M, μ.real {x | t ≤ f x} :=
  (h.int μ).integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x => (h.2 x).1)
    (Eventually.of_forall fun x => (h.2 x).2)

theorem integral_limit {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)]
    {π : Measure E} [IsProbabilityMeasure π] (h : Test f M)
    (hp : ∀ s, MeasurableSet s → Tendsto (fun n => (p n).real s) atTop (𝓝 (π.real s))) :
    Tendsto (fun n => ∫ x, f x ∂p n) atTop (𝓝 (∫ x, f x ∂π)) := by
  simp only [h.layer]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
    (fun n => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => hp _ (measurableSet_le measurable_const h.1))
  · intro n
    have hm : Antitone (fun t => (p n).real {x | t ≤ f x}) := by
      intro s t hst
      exact measureReal_mono (fun x hx => hst.trans hx)
    exact hm.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

end RenewableSelfRevision.HistoricalFieldAudit
