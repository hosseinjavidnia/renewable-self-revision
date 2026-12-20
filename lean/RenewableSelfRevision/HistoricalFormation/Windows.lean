import RenewableSelfRevision.HistoricalFormation.Action
import Mathlib.Tactic.Positivity

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Real

variable {x y s D B C L G w : ℝ}

def effort (D B x : ℝ) := D*x^2 + 2*B/x

theorem down (hD : 0 < D) (hs : 0 < s) (hB : B = D*s^3)
    (hx : 0 < x) (h : x < y) (hy : y ≤ s) : effort D B y < effort D B x := by
  have hp := hx.trans h
  have hg : D*x*y*(x+y) < D*s*s*(s+s) := by
    have hu : D*x*y ≤ D*s*s := by gcongr; linarith
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu (by linarith) (by positivity) (by positivity)
  have h0 : D*x*y*(x+y) < 2*B := by linarith
  rw [← mul_lt_mul_iff_left₀ (mul_pos hx hp)]
  unfold effort
  have h1 := mul_lt_mul_of_pos_left h0 (sub_pos.mpr h)
  field_simp
  linarith

theorem up (hD : 0 < D) (hs : 0 < s) (hB : B = D*s^3)
    (hx : s ≤ x) (h : x < y) : effort D B x < effort D B y := by
  have hp := hs.trans_le hx
  have hy := hp.trans h
  have hg : D*s*s*(s+s) < D*x*y*(x+y) := by
    have hu : D*s*s ≤ D*x*y := by gcongr; linarith
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu (by linarith) (by positivity) (by positivity)
  have h0 : 2*B < D*x*y*(x+y) := by linarith
  rw [← mul_lt_mul_iff_left₀ (mul_pos hp hy)]
  unfold effort
  have h1 := mul_lt_mul_of_pos_left h0 (sub_pos.mpr h)
  field_simp
  linarith

theorem optimum (hD : 0 < D) (hs : 0 < s) (hB : B = D*s^3) (hx : 0 < x) :
    (effort D B s)^3 = 27*D*B^2 ∧ effort D B s ≤ effort D B x ∧
      (effort D B s = effort D B x ↔ x=s) := by
  constructor
  · rw [effort,hB]; field_simp; ring
  rcases lt_trichotomy x s with h|h|h
  · have hl := down hD hs hB hx h le_rfl
    simp [hl.le,hl.ne,h.ne]
  · simp [h]
  have hl := up hD hs hB le_rfl h
  simp [hl.le,hl.ne,h.ne']

theorem required {n b c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (he : 2*(b+c/√n) < G) :
    2*b < G ∧ (2*c/(G-2*b))^2 < n := by
  have hp := sqrt_pos_of_pos hn
  have h : 2*b < G := by linarith [div_nonneg hc hp.le]
  have hu : 2*c/(G-2*b) < √n := by
    rw [div_lt_iff₀ (sub_pos.mpr h)]
    have hh := (div_lt_iff₀ hp).mp (show c/√n < G/2-b by linarith)
    linarith
  refine ⟨h,?_⟩
  have h0 : 0 ≤ 2*c/(G-2*b) := by have := sub_pos.mpr h; positivity
  nlinarith [sq_sqrt hn.le]

theorem prefixFunding {e m loss credits n overhead rem : ℝ}
    (h : m + n*w + overhead < e) (hL : loss ≤ n*w+overhead)
    (hc : 0 ≤ credits) (he : rem = e+credits-loss) :
    m < rem := by linarith

theorem slack {r n overhead rem loss : ℝ}
    (h : n*D + overhead + 2*B*G+L/2*G^2 < s) (hL : 0 ≤ L)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hg : r ≤ G)
    (hl : loss ≤ n*D+overhead) (he : s-loss ≤ rem) :
    2*B*r + L/2*r^2 < rem := by
  have hx : 2*B*r+L/2*r^2 ≤ 2*B*G+L/2*G^2 := by gcongr
  linarith

end RenewableSelfRevision.HistoricalFormation
