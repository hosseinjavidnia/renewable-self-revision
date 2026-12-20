import RenewableSelfRevision.Formation.History
import RenewableSelfRevision.Formation.Grip
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set Finset Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation

namespace Cohort
variable {ξ p : ℝ} (C : Cohort ξ)

theorem tail_lower (he : ξ ∈ Ico (0:ℝ) 1) {u : ℝ}
    (hu : ∀ n, u*C.p n ≤ C.w n) : u ≤ C.h := by
  rw [h,le_div_iff₀ (C.identity he).active_pos,A,← tsum_mul_left]
  refine ((finite he C.bound).mul_left u).tsum_le_tsum ?_ (finite he C.exits)
  intro n
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ ξ^n*(u*C.p n))
    (mul_le_mul_of_nonneg_left (hu n) (pow_nonneg he.1 _))

/-- The subevent of staying active and the distinct subevent of
exiting, both with probability at least p, are measured before erosion. -/
theorem subevent (he : ξ ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) {u : ℝ}
    (hi : ∀ n, p*C.p n ≤ C.p (n+1)) (hw : ∀ n, u*C.p n ≤ C.w n) :
    (1+ξ*u)/(1-ξ*p) ≤ C.T := by
  have he' : ξ ∈ Ico (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have hh := C.identity he'
  have ha : p ≤ C.a := by
    refine C.primer he hp ?_
    intro n
    induction n with
    | zero => simp [C.entrance]
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hp.1).trans (hi n)
  have ht := C.tail_lower he' hw
  rw [hh.formula.2]
  exact div_le_div₀ (add_nonneg zero_le_one (mul_nonneg he.1.le hh.exit_nn))
    (add_le_add_left (mul_le_mul_of_nonneg_left ht he.1.le) _) hh.denom
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ha he.1.le) _)

end Cohort

namespace Exchange
def entry := (0.999999:ℝ)
def receipt := (0.999999:ℝ)
def p := entry*receipt*0.9498/2
def L := (0.91:ℝ)*entry*receipt*0.5506
def cap := (0.95:ℝ)*0.9952*0.9982*((1+0.5506)/2+0.000002)+0.000003

theorem service :
    0.9498 < 0.95*(1-exp (-10))-0.0001-0.0000001 ∧
    0.4998 < (1-exp (-10))/2-0.0001-0.0000001 ∧
    (0.9281:ℝ) < 0.9498*(1-0.0048)*(1-0.0018) := by
  have h := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (10:ℕ) ≠ 0)
  rw [← exp_nat_mul] at h
  norm_num at h
  have he : exp (-10) < 0.00005 := by
    rw [exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    linarith
  exact ⟨by linarith, by linarith, by norm_num⟩

theorem extra {x : ℝ} (hx : x ∈ Icc (0:ℝ) 0.000001) :
    let k := -log (1-0.5506)
    1-exp (-k) = 0.5506 ∧ 1-exp (-(k*(1+x))) ≤ 0.550601 := by
  have he : exp (-1) < 1-0.5506 := by
    rw [exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have hk : -log (1-0.5506) < 1 := by
    linarith [(lt_log_iff_exp_lt (by norm_num)).mpr he]
  dsimp only
  constructor
  · rw [neg_neg,exp_log (by norm_num)]
    norm_num
  rw [mul_add,mul_one,neg_add,neg_neg,exp_add,exp_log (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hk.le hx.1,hx.2,add_one_le_exp (-(-log (1-0.5506)*x))]

theorem calibration :
    p = 0.4748990502004749 ∧ L = 0.501044997908501046 ∧
    (0.501:ℝ) < L ∧ cap = 0.7316851201388160 ∧ cap < 0.731685121 := by
  norm_num [p,L,cap,entry,receipt]

theorem reversal (F R : Cohort 0.99)
    (hf : ∀ n, F.p (n+1) ≤ cap * F.p n)
    (hr : ∀ n, p * R.p n ≤ R.p (n+1))
    (ht : ∀ n, (p/(1-0.99*0.4998))*R.p n ≤ R.w n) :
    F.a ≤ 0.731685121 ∧ F.A < 3.62803 ∧ 3.64372 < R.T ∧
      0.0156916564 < R.T-F.A := by
  have he : (0.99:ℝ) ∈ Ico (0:ℝ) 1 := by norm_num
  have hu := F.active_upper he hf
  have hh := F.identity he
  have h1 : F.A ≤ 1/(1-0.99*cap) := by
    rw [hh.formula.1]
    exact one_div_le_one_div_of_le (by norm_num [cap]) (by linarith)
  have h2 := R.subevent (by norm_num) (p := p) (by norm_num [p,entry,receipt]) hr ht
  norm_num [p,cap,entry,receipt] at h1 h2
  exact ⟨hu.trans calibration.2.2.2.2.le, by linarith,by linarith,by linarith⟩

end Exchange
end RenewableSelfRevision.Formation
