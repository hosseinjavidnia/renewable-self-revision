import RenewableSelfRevision.TenureAudit.Visit

noncomputable section
namespace RenewableSelfRevision.Tenure.Snapshot
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω × ℝ → ℝ} {D : Ω → ℝ} {θ : Ω → Ω} {t : ℝ}

/-- Duration bias times a uniform time in the cycle. A null cycle
contributes nothing under this law. -/
def view (μ : Measure Ω) (D : Ω → ℝ) (F : Ω × ℝ → ℝ) (t : ℝ) :=
  (∫ ω, D ω * (sectionTime F D t ω / D ω) ∂μ) / ∫ ω, D ω ∂μ

theorem duration (μ : Measure Ω) (D : Ω → ℝ) (F : Ω × ℝ → ℝ) (t : ℝ) :
    view μ D F t = (∫ ω, sectionTime F D t ω ∂μ) / ∫ ω, D ω ∂μ := by
  apply congrArg (· / ∫ ω, D ω ∂μ)
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  by_cases hh : D ω = 0
  · simp [sectionTime,hh]
  exact mul_div_cancel₀ _ hh

theorem unit (hp : 0 < ∫ ω, D ω ∂μ) (t : ℝ) : view μ D (fun _ => 1) t = 1 := by
  rw [duration]
  simpa [sectionTime] using div_self hp.ne'

theorem initial {x y : ℝ} (hx : ∫ ω, sectionTime F D 0 ω ∂μ = x)
    (hy : ∫ ω, D ω ∂μ = y) : view μ D F 0 = x / y := by
  rw [duration,hx,hy]

theorem stationary [IsProbabilityMeasure μ] (hd : Measurable D) (hn : ∀ ω, 0 ≤ D ω)
    (hi : Integrable D μ) (hθ : MeasurePreserving θ μ μ)
    (hf : Measurable F) (h : ∀ p, ‖F p‖ ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ᵐ ω ∂μ, ∀ s, 0 ≤ s → F (ω,D ω+s) = F (θ ω,s)) :
    view μ D F t = view μ D F 0 := by
  let G := sectionTime F (fun _ => t) 0
  have hg : Measurable G := measurable hf measurable_const (fun _ => ht) 0
  have hg' : Integrable G μ :=
    section_integrable hf h measurable_const (fun _ => ht) (integrable_const _) 0
  have hm : (∫ ω, (G ∘ θ) ω ∂μ) = ∫ ω, G ω ∂μ := by
    simp only [Function.comp_apply]
    rw [←integral_map hθ.measurable.aemeasurable hg.aestronglyMeasurable,hθ.map_eq]
  rw [duration,duration]
  apply congrArg (· / ∫ ω, D ω ∂μ)
  apply add_right_cancel (b:=∫ ω, G ω ∂μ)
  rw [←integral_add (section_integrable hf h hd hn hi t) hg',←hm,
    ←integral_add (section_integrable hf h hd hn hi 0)
      ((hθ.integrable_comp hg.aestronglyMeasurable).mpr hg')]
  exact integral_congr_ae (hs.mono fun ω hω => translated hf h ht ω hω)

end RenewableSelfRevision.Tenure.Snapshot
