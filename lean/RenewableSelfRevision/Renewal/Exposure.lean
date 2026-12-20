import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Joint service and change bounds on a tested branch, conditional on a fixed
initial drive. The cells are *absolute masses* of the live branch, so the
zero-live case needs no conditional probabilities. Matching refers to the
late demand. A bare opportunity flag and a funded live trial are separate.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal

/-- First letter = match/wrong, second = service/fail, third = opposite/old. -/
structure LiveCells where
  mso : ℝ
  msi : ℝ
  mfo : ℝ
  mfi : ℝ
  wso : ℝ
  wsi : ℝ
  wfo : ℝ
  wfi : ℝ
  nonnegative : 0 ≤ mso ∧ 0 ≤ msi ∧ 0 ≤ mfo ∧ 0 ≤ mfi ∧
    0 ≤ wso ∧ 0 ≤ wsi ∧ 0 ≤ wfo ∧ 0 ≤ wfi

namespace LiveCells

def matched (c : LiveCells) := c.mso + c.msi + c.mfo + c.mfi
def wrong (c : LiveCells) := c.wso + c.wsi + c.wfo + c.wfi
def live (c : LiveCells) := c.matched + c.wrong
def opposite (c : LiveCells) := c.mso + c.mfo + c.wso + c.wfo
def service (c : LiveCells) := c.mso + c.msi + c.wso + c.wsi

theorem live_nonneg (c : LiveCells) : 0 ≤ c.live := by
  obtain ⟨a,b,d,e,f,g,h,i⟩ := c.nonnegative
  unfold live matched wrong
  linarith

/-- No independence of preparation, reliability, load or service is used. -/
theorem service_bound (c : LiveCells) {p h l : ℝ} (horder : l ≤ h)
    (hp : c.live * p ≤ c.matched) (hh : c.matched * h ≤ c.mso + c.msi)
    (hl : c.wrong * l ≤ c.wso + c.wsi) :
    c.live * (p * h + (1 - p) * l) ≤ c.service := by
  have ht := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr horder)
  unfold live at ht ⊢
  unfold service
  linarith

/-- The probability of a correct serviced turn depends on the late load.
This bound uses the measured mass of late opposite loads, even if correlated
with errors. -/
theorem turn_bound (c : LiveCells) {p h : ℝ} (h0 : 0 ≤ h)
    (hp : c.live * p ≤ c.matched) (hh : c.matched * h ≤ c.mso + c.msi) :
    max 0 (c.live * p * h + c.opposite - c.live) ≤ c.mso := by
  have ht := mul_le_mul_of_nonneg_right hp h0
  obtain ⟨a,_,_,e,_,g,_,i⟩ := c.nonnegative
  apply max_le a
  unfold opposite live matched wrong
  unfold live matched wrong at ht
  unfold matched at hh
  linarith

theorem turn_lower (c : LiveCells) {p h q r : ℝ} (h0 : 0 ≤ h)
    (hp : c.live * p ≤ c.matched) (hh : c.matched * h ≤ c.mso + c.msi)
    (hq : c.live * q ≤ c.opposite) (hr : r ≤ c.live) :
    r * max 0 (p * h + q - 1) ≤ c.mso := by
  have ht := c.turn_bound h0 hp hh
  have hm := le_trans (le_max_right _ _) ht
  have hnn := le_trans (le_max_left _ _) ht
  apply le_trans (mul_le_mul_of_nonneg_right hr (le_max_left _ _))
  rcases le_total (p*h + q - 1) 0 with hneg | hpos
  · rw [max_eq_left hneg, mul_zero]
    exact hnn
  · rw [max_eq_right hpos]
    linarith

/-- The direct branch and the genuine funded opportunity need different
weights when the inlet can be empty. Additional service after failure of
a live trial can only improve this lower bound. -/
theorem service_with_shortage (c : LiveCells)
    {G u a s b₀ b₁ p h l D₀ D₁ extra : ℝ}
    (horder : l ≤ h) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : c.live * p ≤ c.matched) (hh : c.matched * h ≤ c.mso + c.msi)
    (hl : c.wrong * l ≤ c.wso + c.wsi)
    (hd₀ : G * (1-u) * b₀ ≤ D₀) (hd₁ : G * u * (1-a) * b₁ ≤ D₁)
    (hr : G * u * a * s ≤ c.live) (he : 0 ≤ extra) :
    G * ((1-u)*b₀ + u*((1-a)*b₁ + a*s*(p*h+(1-p)*l))) ≤
      D₀ + D₁ + c.service + extra := by
  have hprob := add_nonneg (mul_nonneg hp0 (hl0.trans horder))
    (mul_nonneg (sub_nonneg.mpr hp1) hl0)
  have ht := (mul_le_mul_of_nonneg_right hr hprob).trans (c.service_bound horder hp hh hl)
  linarith

/-- Initial sign fair, late sign redrawn fairly. A match with service on
all old loads and four fifths of opposite loads gives 9/10 service but
only 2/5 correct changes. -/
def fairLate : LiveCells :=
  ⟨2/5, 1/2, 0, 0, 0, 0, 1/10, 0, by norm_num⟩

example : fairLate.live = 1 ∧ fairLate.opposite = 1/2 ∧
    fairLate.service = 9/10 ∧ fairLate.mso < fairLate.service / 2 ∧
    fairLate.mso = max 0 (fairLate.service + fairLate.opposite - 1) := by
  norm_num [fairLate, live, matched, wrong, opposite, service]

end LiveCells
end RenewableSelfRevision.Renewal
