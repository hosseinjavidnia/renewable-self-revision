import RenewableSelfRevision.Tenure.Tables

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation
open scoped Classical
variable {x y d a b t u v ξ r l H : ℝ}

theorem better (hd : 0 < d) (hb : 0 < b) (ht : 0 < t) :
    b*u/d < a*t/d ↔ u/t < a/b := by
  rw [div_lt_div_iff_of_pos_right hd,div_lt_div_iff₀ ht hb,mul_comm u]

theorem enriched (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    a/b < (a*t/d)/(b*u/d) ↔ u < t := by
  rw [div_div_div_cancel_right₀ hd.ne',div_lt_div_iff₀ hb (mul_pos hb hu)]
  conv_rhs => rw [←mul_lt_mul_iff_right₀ (mul_pos ha hb)]
  constructor <;> intro h <;> linarith

theorem majority (hd : 0 < d) : 1/2 < x/d ↔ d-x < x := by
  rw [div_lt_div_iff₀ (by norm_num) hd]
  constructor <;> intro h <;> linarith

theorem weak_envelope {A T A' T' h k : ℝ}
    (m : Formation.Tenure ξ A T a h) (m' : Formation.Tenure ξ A' T' b k)
    (he : 0 < ξ) (hu : b ≤ r) (hl : l ≤ a) (hk : k ≤ H)
    (ht : H < (l-r)/(1-ξ*l)) : T' < A := by
  have hp := m.denom
  have hq : 0 < 1-ξ*l := hp.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hl he.le) _)
  rw [(m.compare m' he).1,(m.compare m' he).2.1,lt_div_iff₀ hp]
  exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hl he.le) _) m'.exit_nn).trans
    (mul_le_mul_of_nonneg_right hk hq.le)).trans_lt
    (((lt_div_iff₀ hq).mp ht).trans_le (sub_le_sub hl hu))

theorem commissioned : (0.995:ℝ)*0.794 > 0.779 ∧ (0.995:ℝ)*0.928 > 0.501 ∧
    (0.737:ℝ)+0.001 = 0.738 ∧ (0.05:ℝ)+0.001 = 0.051 ∧
    R wall < L 0.79 ∧ R pair < L 0.91 := by
  rw [grip_table.2.2.1,grip_table.2.2.2.2.2]
  norm_num [L]

open Formation.Exchange in
theorem reversal_numbers :
    (0.9498:ℝ)*(1-0.0048)*(1-0.0018) = 0.943539526272 ∧
    (0.95:ℝ)*0.550601 > 0.05 ∧
    0.9952*0.9982*(0.95+0.95*0.550601)/2+0.000003 < cap ∧
    0.501 < cap ∧ rounds p 0.4748990502005 13 ∧
    3.6280293134 < 1/(1-0.99*cap) ∧ 1/(1-0.99*cap) < 3.6280293135 ∧
    3.6437209699 < (1+0.99*p/(1-0.99*0.4998))/(1-0.99*p) ∧
    (1+0.99*p/(1-0.99*0.4998))/(1-0.99*p) < 3.6437209700 ∧
    rounds ((p+p/(1-0.99*0.4998))/(1+0.99*p/(1-0.99*0.4998))) 0.7328841160 10 ∧
    rounds cap 0.7316851201 10 ∧
    (1+0.99*p/(1-0.99*0.4998))/(1-0.99*p)-1/(1-0.99*cap) > 0.0156916564 := by
  norm_num [p,entry,receipt,cap,rounds]

end RenewableSelfRevision.Tenure
