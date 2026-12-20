import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RenewableSelfRevision.Operations

/-- Arithmetic shift is floor division on signed words. -/
def tick (r x z : ℤ) := x+(z-x)/r

theorem tick_mono {r x y : ℤ} (hr : 1 ≤ r) (h : x ≤ y) (z : ℤ) :
    tick r x z ≤ tick r y z := by
  have hp : 0 < r := by omega
  have hxy : y-x ≤ (y-x)*r := by nlinarith
  have ha : x*r+(z-x) ≤ y*r+(z-y) := by nlinarith
  have hb := Int.ediv_le_ediv hp ha
  simpa only [add_comm (x*r), add_comm (y*r), Int.add_mul_ediv_right _ _ (ne_of_gt hp),
     add_comm (_ / r), tick] using hb

theorem tick_range {r x z L H : ℤ} (hr : 1 ≤ r) (hx : L ≤ x ∧ x ≤ H)
    (hz : L ≤ z ∧ z ≤ H) : L ≤ tick r x z ∧ tick r x z ≤ H := by
  have hp : 0 < r := by omega
  have lower := tick_mono hr hx.1 z
  have upper := tick_mono hr hx.2 z
  have a : 0 ≤ (z-L)/r := Int.ediv_nonneg (by omega) (by omega)
  have b : (z-H)/r ≤ 0 := by
    simpa using Int.ediv_le_ediv hp (show z-H ≤ 0 by omega)
  unfold tick at *
  omega

def readTrace (r x : ℤ) : List ℤ → ℤ
  | [] => x
  | z::xs => readTrace r (tick r x z) xs

theorem trace_mono {r x y : ℤ} (hr : 1 ≤ r) (h : x ≤ y) (xs : List ℤ) :
    readTrace r x xs ≤ readTrace r y xs := by
  induction xs generalizing x y with
  | nil => exact h
  | cons z zs ih => exact ih (tick_mono hr h z)

/-- The backwards sampler can stop exactly when extreme incoming states couple. -/
theorem coalesced {r x L H : ℤ} (hr : 1 ≤ r) (hx : L ≤ x ∧ x ≤ H)
    (early late : List ℤ) (inside : ∀ z ∈ early, L ≤ z ∧ z ≤ H)
    (coalesce : readTrace r L late = readTrace r H late) :
    readTrace r x (early++late) = readTrace r L late := by
  induction early generalizing x with
  | nil =>
    apply le_antisymm
    · rw [coalesce]; exact trace_mono hr hx.2 late
    · exact trace_mono hr hx.1 late
  | cons z zs ih =>
    exact ih (tick_range hr hx (inside z (by simp))) (fun w h => inside w (by simp [h]))

/-- Both certified binary e-value thresholds are redundant under the strobe
threshold but neither threshold is low enough to authorize a positive display. -/
theorem high_authority (score : ℤ) (h : 8388608 ≤ 24*score) :
    65161 ≤ score ∧ 163611 ≤ score ∧ 349526 ≤ score := by omega

/-- At equal prior odds, one-sided error bounds suffice even with missing lines. -/
theorem fair_error {good wrong u v : ℝ} (hg : 1-u ≤ good) (hw : wrong ≤ v)
    (hz : 0 ≤ wrong) (hu : u < 1) :
    wrong / (good + wrong) ≤ v / (1-u+v) := by
  have a : 0 < good+wrong := by linarith
  have b : 0 < 1-u+v := by linarith
  rw [div_le_div_iff₀ a b]
  nlinarith [mul_le_mul_of_nonneg_right hg hz, mul_le_mul_of_nonneg_right hw (show 0 ≤ good by linarith)]

theorem no_report_overallocation (a : ℝ) (ha : a = 1/320) :
    8*a + 4*(1/160 : ℝ) = 1/20 := by rw [ha]; norm_num

end RenewableSelfRevision.Operations

