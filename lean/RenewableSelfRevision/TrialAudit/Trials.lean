import RenewableSelfRevision.WitnessAudit.Edges
import RenewableSelfRevision.HistoricalFormation.Random
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def offered (n : ℕ) (p : ℝ) := 1-(1-p)^n

theorem intersection [Fintype ι] {E : ι → Set Ω} (h : iIndepSet E μ) :
    μ.real (⋂ i, E i) = ∏ i, μ.real (E i) := by
  have he : (⋂ i, E i) = ⋂ i ∈ Finset.univ, E i := by simp
  rw [he,measureReal_def,h.meas_biInter,ENNReal.toReal_prod]
  rfl

theorem noHit [Fintype ι] {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i))
    (h : iIndepSet (fun i => (E i)ᶜ) μ) :
    μ.real (⋃ i, E i) = 1 - ∏ i, (1-μ.real (E i)) := by
  haveI := h.isProbabilityMeasure
  have he : (⋃ i, E i) = (⋂ i, (E i)ᶜ)ᶜ := by simp
  rw [he,measureReal_compl (.iInter fun i => (hm i).compl),measureReal_univ_eq_one,intersection h]
  simp_rw [measureReal_compl (hm _),measureReal_univ_eq_one]

theorem iid [Fintype ι] {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i))
    (h : iIndepSet (fun i => (E i)ᶜ) μ) {p : ℝ} (hp : ∀ i, μ.real (E i) = p) :
    μ.real (⋃ i, E i) = offered (Fintype.card ι) p := by
  rw [noHit hm h]
  simp [hp,offered]

theorem lower [Fintype ι] {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i))
    (h : iIndepSet (fun i => (E i)ᶜ) μ) {p : ℝ} (hp : ∀ i, p ≤ μ.real (E i)) :
    offered (Fintype.card ι) p ≤ μ.real (⋃ i, E i) := by
  haveI := h.isProbabilityMeasure
  rw [offered,noHit hm h]
  apply sub_le_sub_left
  simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun i => 1-μ.real (E i))
    (g:=fun _ => 1-p) (fun _ _ => sub_nonneg.mpr (by rw [←measureReal_univ_eq_one (μ:=μ)]; exact measureReal_mono (subset_univ _)))
    (fun i _ => sub_le_sub_left (hp i) 1)

theorem union_bound [Fintype ι] [IsProbabilityMeasure μ] {E : ι → Set Ω}
    {p : ℝ} (h : ∀ i, μ.real (E i) ≤ p) :
    μ.real (⋃ i, E i) ≤ Fintype.card ι * p := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

end RenewableSelfRevision.TrialAudit
