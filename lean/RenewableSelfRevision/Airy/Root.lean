import RenewableSelfRevision.Airy.Decay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Identification of the magnitude of the first negative Airy zero.
A comparison against one positive sine arch forces a first crossing. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Set Filter Topology Real

def crossings := {r : ℝ | 0 ≤ r ∧ ai (-r) ≤ 0}
def a₁ := sInf crossings

theorem has_crossing : crossings.Nonempty := by
  by_contra hn
  have hp (x : ℝ) (hx : x ≤ 0) : 0 < ai x := by
    by_contra! h
    exact hn ⟨-x,neg_nonneg.mpr hx,by simpa using h⟩
  let W (x : ℝ) := ai' x * sin (x+1+π) - ai x * cos (x+1+π)
  have hd (x : ℝ) : HasDerivAt W ((x+1)*ai x*sin (x+1+π)) x := by
    have he := ((hasDerivAt_id' x).add_const 1).add_const π
    refine (((dai' x).mul he.sin).sub ((dai x).mul he.cos)).congr_deriv ?_
    ring
  have hc : Continuous W := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ha : AntitoneOn W (Icc (-1-π) (-1)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨h,h'⟩ := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp x (by linarith)).le)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have h : -1-π ≤ -1 := by linarith [pi_pos]
  have he := ha (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold W at he
  rw [show -1-π+1+π=0 by ring] at he
  simp at he
  linarith [hp (-1) (by norm_num),hp (-1-π) (by linarith [pi_pos])]

theorem bounded_crossings : BddBelow crossings := ⟨0,fun _ h => h.1⟩

theorem first_crossing : a₁ ∈ crossings := by
  have hc : IsClosed crossings := isClosed_Ici.inter
    (isClosed_le (ai_continuous.comp continuous_neg) continuous_const)
  exact hc.csInf_mem has_crossing bounded_crossings

theorem root_pos : 0 < a₁ := by
  refine lt_of_le_of_ne first_crossing.1 ?_
  intro h
  have he := first_crossing.2
  rw [← h,neg_zero,ai_zero] at he
  linarith

theorem positive_right {x : ℝ} (hx : -a₁ < x) : 0 < ai x := by
  rcases le_total 0 x with h|h
  · exact ai_pos h
  by_contra! he
  have hu : -x ∈ crossings := ⟨neg_nonneg.mpr h,by simpa using he⟩
  have hl : a₁ ≤ -x := csInf_le bounded_crossings hu
  linarith

theorem first_zero : ai (-a₁) = 0 := by
  refine le_antisymm first_crossing.2 ?_
  refine ge_of_tendsto (ai_continuous.continuousWithinAt (x:=-a₁) (s:=Ioi (-a₁))) ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact (positive_right hx).le

theorem negative_left {b : ℝ} (hb : a₁ < b) : ∃ t, a₁ < t ∧ t < b ∧ ai (-t) < 0 := by
  by_contra! hn
  have h : IsLocalMin ai (-a₁) := by
    filter_upwards [eventually_gt_nhds (neg_lt_neg hb)] with x hx
    change ai (-a₁) ≤ ai x
    rcases lt_trichotomy (-a₁) x with h|h|h
    · exact first_zero.le.trans (positive_right h).le
    · exact (congrArg ai h).le
    rw [first_zero]
    simpa using hn (-x) (by linarith) (by linarith)
  have he := ai_wronskian (-a₁)
  rw [first_zero,h.hasDerivAt_eq_zero (dai _)] at he
  linarith

end RenewableSelfRevision.Airy
