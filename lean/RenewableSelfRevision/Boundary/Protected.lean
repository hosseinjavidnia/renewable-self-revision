import RenewableSelfRevision.Boundary.Cells
import RenewableSelfRevision.Boundary.Response

/-! All inputs are joint-mass inequalities. No positive lower bound
on a conditioning denominator is needed. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Renewal

structure Floors where
  G : ℝ
  u : ℝ
  s : ℝ
  p : ℝ
  h : ℝ
  l : ℝ
  pre : G ∈ Set.Icc (0:ℝ) 1
  offered : u ∈ Set.Icc (0:ℝ) 1
  reaches : s ∈ Set.Icc (0:ℝ) 1
  accurate : p ∈ Set.Icc (0:ℝ) 1
  low : 0 ≤ l
  higher : l < h
  high : h ≤ 1

namespace Floors
def tested (F : Floors) := F.p*F.h + (1-F.p)*F.l
def floor (F : Floors) (b : ℝ) := F.G*((1-F.u)*b+F.u*F.s*F.tested)
def live (F : Floors) := F.G*F.u*F.s

theorem h_nn (F : Floors) : 0 ≤ F.h := F.low.trans F.higher.le
theorem live_nn (F : Floors) : 0 ≤ F.live := mul_nonneg
  (mul_nonneg F.pre.1 F.offered.1) F.reaches.1
theorem test_nn (F : Floors) : 0 ≤ F.tested := add_nonneg
  (mul_nonneg F.accurate.1 F.h_nn) (mul_nonneg (sub_nonneg.mpr F.accurate.2) F.low)
end Floors

variable {Ω : Type*} [MeasurableSpace Ω]

structure Trial (F : Floors) (E : Events Ω) (μ : Measure Ω) (b : ℝ) : Prop where
  prep : F.G ≤ μ.real E.prepared
  offer : μ.real (E.prepared ∩ E.offer) = μ.real E.prepared * F.u
  act : μ.real (E.prepared ∩ E.offer) * F.s ≤ μ.real E.live
  accuracy : μ.real E.live * F.p ≤ μ.real (E.live ∩ E.correct)
  right : μ.real (E.live ∩ E.correct) * F.h ≤ μ.real ((E.live ∩ E.correct) ∩ E.service)
  wrong : μ.real (E.live \ E.correct) * F.l ≤ μ.real ((E.live \ E.correct) ∩ E.service)
  baseline : 0 ≤ b
  direct : μ.real (E.prepared \ E.offer) * b ≤ μ.real E.direct

namespace Trial
variable {F : Floors} {E : Events Ω} {μ : Measure Ω} {b q : ℝ}
    (T : Trial F E μ b) [IsFiniteMeasure μ]

include T

theorem live_bound : F.live ≤ (E.cells μ).live := by
  rw [E.live_cells]
  refine le_trans ?_ T.act
  rw [T.offer]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right T.prep F.offered.1) F.reaches.1

theorem direct_bound : F.G*(1-F.u)*b ≤ μ.real E.direct := by
  have he := measureReal_inter_add_diff (μ:=μ) (s:=E.prepared) E.mu
  rw [T.offer] at he
  refine le_trans (mul_le_mul_of_nonneg_right ?_ T.baseline) T.direct
  exact (mul_le_mul_of_nonneg_right T.prep (sub_nonneg.mpr F.offered.2)).trans_eq (by linarith)

theorem conditional : (E.cells μ).live * F.tested ≤ (E.cells μ).service := by
  apply LiveCells.service_bound _ F.higher.le
  · rw [E.live_cells,(E.match_cells μ).1]
    exact T.accuracy
  · rw [(E.match_cells μ).1,(E.service_cells μ).1]
    exact T.right
  rw [(E.match_cells μ).2,(E.service_cells μ).2]
  exact T.wrong

theorem success : F.floor b ≤ μ.real E.service := by
  refine le_trans ?_ (E.paid_mass μ)
  unfold Floors.floor
  have he := (mul_le_mul_of_nonneg_right T.live_bound F.test_nn).trans T.conditional
  unfold Floors.live at he
  linarith [T.direct_bound]

theorem change (hq : μ.real E.live * q ≤ μ.real (E.live ∩ E.opposite)) :
    F.live * max 0 (F.p*F.h+q-1) ≤ μ.real E.turn := by
  change _ ≤ (E.cells μ).mso
  refine LiveCells.turn_lower _ F.h_nn ?_ ?_ ?_ T.live_bound
  · rw [E.live_cells,(E.match_cells μ).1]
    exact T.accuracy
  · rw [(E.match_cells μ).1,(E.service_cells μ).1]
    exact T.right
  rwa [E.live_cells,E.opposite_cells]

end Trial

def fair (μ : Bool → Measure Ω) (A : Set Ω) :=
  ((μ true).real A+(μ false).real A)/2

namespace Events
variable {F : Floors} {E : Events Ω} {μ : Bool → Measure Ω} {b q : Bool → ℝ} {β : ℝ}
    [∀ e, IsFiniteMeasure (μ e)]
    (T : ∀ e, Trial F E (μ e) (b e))

include T

theorem sufficient (hb : β ≤ (b true+b false)/2) :
    F.floor β ≤ fair μ E.service := by
  have hu := mul_le_mul_of_nonneg_left hb
    (mul_nonneg F.pre.1 (sub_nonneg.mpr F.offered.2))
  have hi := (T true).success
  have hj := (T false).success
  unfold Floors.floor at hi hj ⊢
  unfold fair
  linarith

theorem paired_changes (hq : ∀ e, (μ e).real E.live * q e ≤ (μ e).real (E.live ∩ E.opposite)) :
    F.live/2 * (max 0 (F.p*F.h+q true-1)+max 0 (F.p*F.h+q false-1)) ≤ fair μ E.turn := by
  unfold fair
  linarith [(T true).change (hq true),(T false).change (hq false)]

theorem changing (e : Bool) {ξ : ℝ} (hξ : (μ e).real (E.live \ E.opposite) ≤ (μ e).real E.live * ξ) :
    F.live * max 0 (F.p*F.h-ξ) /2 ≤ fair μ E.turn := by
  have he := measureReal_inter_add_diff (μ:=μ e) (s:=E.live) E.mo
  have h := (T e).change (q:=1-ξ) (by linarith)
  rw [show F.p*F.h+(1-ξ)-1 = F.p*F.h-ξ by ring] at h
  unfold fair
  cases e <;> linarith [measureReal_nonneg (μ:=μ true) (s:=E.turn),
    measureReal_nonneg (μ:=μ false) (s:=E.turn)]

theorem forced (e : Bool) (ho : (μ e).real (E.live \ E.opposite) = 0) :
    F.live * F.p * F.h /2 ≤ fair μ E.turn := by
  have ht := changing T e (ξ:=0) (by simp [ho])
  rwa [sub_zero,max_eq_right (mul_nonneg F.accurate.1 F.h_nn),←mul_assoc] at ht

omit T [∀ e, IsFiniteMeasure (μ e)] in
theorem regenerate {g : ℝ} {A R : Set Ω} (h : ∀ e,
    (μ e).real A * g ≤ (μ e).real (A ∩ R)) :
    fair μ A * g ≤ fair μ (A ∩ R) := by
  unfold fair
  linarith [h true,h false]

end Events
end RenewableSelfRevision.Boundary
