import RenewableSelfRevision.Tenure.Cycles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace RenewableSelfRevision.Tenure.Snapshot
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω × ℝ → ℝ} {D : Ω → ℝ} {θ : Ω → Ω} {t : ℝ}


def sectionTime (F : Ω × ℝ → ℝ) (D : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in (0:ℝ)..D ω, F (ω,t+u)

theorem measurable (hf : Measurable F) (hd : Measurable D) (hn : ∀ ω, 0 ≤ D ω)
    (t : ℝ) : Measurable (sectionTime F D t) := by
  let B : Set (Ω × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ D p.1}
  have hb : MeasurableSet B := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hd.comp measurable_fst))
  let G (p : Ω × ℝ) := F (p.1,t+p.2)
  have hg : Measurable G :=
    hf.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hs : StronglyMeasurable (fun ω => ∫ u : ℝ, B.indicator G (ω,u)) :=
    (hg.indicator hb).stronglyMeasurable.integral_prod_right'
  have he : sectionTime F D t = fun ω => ∫ u : ℝ, B.indicator G (ω,u) := by
    funext ω
    rw [sectionTime,intervalIntegral.integral_of_le (hn ω),←integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact hs.measurable

theorem section_integrable (hf : Measurable F) (h : ∀ p, ‖F p‖ ≤ 1) (hd : Measurable D)
    (hn : ∀ ω, 0 ≤ D ω) (hi : Integrable D μ) (t : ℝ) : Integrable (sectionTime F D t) μ := by
  apply hi.mono' (measurable hf hd hn t).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  unfold sectionTime
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u _ => h (ω,t+u))).trans_eq (by simp [abs_of_nonneg (hn ω)])

theorem translated (hf : Measurable F) (h : ∀ p, ‖F p‖ ≤ 1) (ht : 0 ≤ t)
    (ω : Ω) (hs : ∀ s, 0 ≤ s → F (ω,D ω+s) = F (θ ω,s)) :
    sectionTime F D t ω + sectionTime F (fun _ => t) 0 ω =
    sectionTime F D 0 ω + sectionTime F (fun _ => t) 0 (θ ω) := by
  let f (s : ℝ) := F (ω,s)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hm : Measurable f := hf.comp (measurable_const.prodMk measurable_id)
    exact (intervalIntegrable_const (c:=(1:ℝ))).mono_fun hm.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [f] using h (ω,s))
  have he : (∫ s in (0:ℝ)..t, F (θ ω,s)) = ∫ s in (0:ℝ)..t, f (D ω+s) := by
    refine intervalIntegral.integral_congr fun s hst => (hs s ?_).symm
    rw [uIcc_of_le ht] at hst
    exact hst.1
  simp only [sectionTime,zero_add,he]
  change (∫ u in (0:ℝ)..D ω, f (t+u)) + (∫ u in (0:ℝ)..t, f u) = (∫ u in (0:ℝ)..D ω, f u) + _
  rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left,
    add_zero,add_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi ..) (hi ..),
    intervalIntegral.integral_add_adjacent_intervals (hi ..) (hi ..),add_comm t]

end RenewableSelfRevision.Tenure.Snapshot
