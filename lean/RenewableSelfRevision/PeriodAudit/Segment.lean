import RenewableSelfRevision.PeriodAudit.Ray
import Mathlib.Analysis.ODE.Gronwall
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

open MeasureTheory
variable {a b : ℝ} {y z : ℝ → V} {v : V → V}

def step (v : V → V) (a b : ℝ) (y : ℝ → V) :=
  ContinuousOn y (Icc a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt y (v (y t)) t

theorem right_step (hv : Continuous v) (hy : step v a b y) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt y (v (y t)) (Ici t) t := by
  let f (s : ℝ) := v (y (max a (min s b)))
  have hb := ht.1.trans ht.2.le
  have hc : Continuous f := hv.comp (hy.1.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun s => ⟨le_max_left ..,max_le hb (min_le_right _ _)⟩))
  have he (s : ℝ) (hs : s ∈ Icc a b) : f s = v (y s) := by
    simp [f,min_eq_left hs.2,max_eq_right hs.1]
  have hx (x : ℝ) (hu : x ∈ Icc a b) :
      y x = (∫ s in a..x, f s) + y a := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=y) (f':=f) hu.1
      (hy.1.mono (Icc_subset_Icc le_rfl hu.2))
      (fun r hr => by
        have h : r ∈ Ioo a b := ⟨hr.1,hr.2.trans_le hu.2⟩
        rw [he _ (Ioo_subset_Icc_self h)]
        exact hy.2 _ h)
      (hc.intervalIntegrable _ _)
    rw [hh,sub_add_cancel]
  have ha := ((intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable a t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const
      (y a)).hasDerivWithinAt (s:=Ici t)
  rw [← he t (Ico_subset_Icc_self ht)]
  apply ha.congr_of_eventuallyEq _ (hx t (Ico_subset_Icc_self ht))
  filter_upwards [Icc_mem_nhdsGE ht.2] with s hs
  exact hx _ ⟨ht.1.trans hs.1,hs.2⟩

theorem unique (hv : ContDiff ℝ 1 v) (hy : step v a b y) (hz : step v a b z)
    (he : y a = z a) : EqOn y z (Icc a b) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.1
  let S := Metric.closedBall (0:V) (max A B)
  have hc : IsCompact S := isCompact_closedBall ..
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (hv.continuous_fderiv le_rfl).continuousOn
  have hl : LipschitzOnWith L.toNNReal v S :=
    (convex_closedBall (0:V) _).lipschitzOnWith_of_nnnorm_fderiv_le
      (𝕜:=ℝ) (fun _ _ => hv.differentiable le_rfl _)
      (fun t ht => show (‖fderiv ℝ v t‖₊:ℝ) ≤ _ from (hL _ ht).trans (Real.le_coe_toNNReal _))
  refine ODE_solution_unique_of_mem_Icc_right (v:=fun _ => v) (s:=fun _ => S) (fun _ _ => hl)
    hy.1 (right_step hv.continuous hy) ?_ hz.1 (right_step hv.continuous hz) ?_ he
  · intro s hs
    rw [show S = Metric.closedBall (0:V) (max A B) from rfl,Metric.mem_closedBall,dist_zero_right]
    exact (hA s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
  intro s hs
  rw [show S = Metric.closedBall (0:V) (max A B) from rfl,Metric.mem_closedBall,dist_zero_right]
  exact (hB s (Ico_subset_Icc_self hs)).trans (le_max_right _ _)

end RenewableSelfRevision.PeriodAudit
