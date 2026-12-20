import RenewableSelfRevision.TrialAudit.Candidates
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

/-- Mass of a prior qualifying event still waiting, with the two integrated count
identities stopped at the first event. Time is elapsed from the start of waiting. -/
structure Waiting (S total pick : ℝ → ℝ) (P : ℝ) : Prop where
  decreasing : AntitoneOn S (Ici 0)
  alive : ∀ t, 0 ≤ t → 0 ≤ S t
  integrable : ∀ t, 0 ≤ t → IntervalIntegrable total volume 0 t
  chosen : ∀ t, 0 ≤ t → IntervalIntegrable pick volume 0 t
  balance : ∀ t, 0 ≤ t → (∫ u in (0:ℝ)..t, total u) = S 0 - S t
  included : ∀ t, 0 ≤ t → (∫ u in (0:ℝ)..t, pick u) ≤ P

variable {S total pick : ℝ → ℝ} {P a b t : ℝ}
namespace Waiting
theorem finite (h : Waiting S total pick P) (ha : 0 < a) (ht : 0 < t)
    (hl : ∀ u, 0 ≤ u → a * S u ≤ total u) : S t ≤ S 0/(t*a) := by
  have he : (∫ _ in (0:ℝ)..t, a*S t) ≤ (∫ u in (0:ℝ)..t, total u) := by
    refine intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      (h.integrable t ht.le) ?_
    intro u hu
    exact (mul_le_mul_of_nonneg_left (h.decreasing hu.1 ht.le hu.2) ha.le).trans (hl _ hu.1)
  rw [h.balance t ht.le,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  rw [le_div_iff₀ (mul_pos ht ha)]
  nlinarith [h.alive _ ht.le]

theorem terminates (h : Waiting S total pick P) (ha : 0 < a)
    (hl : ∀ u, 0 ≤ u → a * S u ≤ total u) : Tendsto S atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=S 0)).div_atTop (tendsto_id.atTop_mul_const ha))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu; exact h.alive u hu
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu; exact h.finite ha hu hl

theorem portion (h : Waiting S total pick P) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ u, 0 ≤ u → a * S u ≤ pick u)
    (hu : ∀ u, 0 ≤ u → total u ≤ b * S u)
    (hp : ∀ u, 0 ≤ u → pick u ≤ total u) :
    S 0 * (a/b) ≤ P := by
  have ht := h.terminates ha (fun u he => (hl u he).trans (hp u he))
  have hz := (ht.const_sub (S 0)).mul_const (a/b)
  rw [sub_zero] at hz
  refine le_of_tendsto hz ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t hs
  rw [← h.balance t hs,←intervalIntegral.integral_mul_const]
  refine le_trans ?_ (h.included t hs)
  refine intervalIntegral.integral_mono_on hs ((h.integrable _ hs).mul_const _)
    (h.chosen _ hs) ?_
  intro u hxu
  refine le_trans ?_ (hl _ hxu.1)
  calc
    _ ≤ b * S u * (a/b) := mul_le_mul_of_nonneg_right (hu _ hxu.1) (div_pos ha hb).le
    _ = _ := by field_simp
end Waiting

end RenewableSelfRevision.TrialAudit
