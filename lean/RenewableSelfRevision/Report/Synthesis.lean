import RenewableSelfRevision.Report.Accounting
import RenewableSelfRevision.Report.Blocks
import RenewableSelfRevision.Report.Coupling
import RenewableSelfRevision.Report.Exposure
import RenewableSelfRevision.Report.Filter
import RenewableSelfRevision.Report.Gradient
import RenewableSelfRevision.Report.Guard
import RenewableSelfRevision.Report.Likelihood
import RenewableSelfRevision.Report.Margins
import RenewableSelfRevision.Report.Paid
import RenewableSelfRevision.Report.Pooling
import RenewableSelfRevision.Report.Stirling
import RenewableSelfRevision.Report.Suffix
import RenewableSelfRevision.Report.Tails
import RenewableSelfRevision.Report.Tiles

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

theorem exact_rejection {n k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k ≤ n) :
    let m := ⌊(n+1)*p⌋₊
    let d := width (variance n p)
    let j := index k m/d
    (2:ℝ)^j * (mass n p k/mass n p m) ≤ 1 ∧
    obtained n m d j k p /
      (∑ i ∈ range (n+1), obtained n m d (index i m/d) i p) = mass n p k := by
  intro m d j
  have hn : m ≤ n := by
    refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ?_)
    push_cast
    nlinarith
  have hm : nearMode n p m := by
    have hh := Nat.lt_floor_add_one ((n+1)*p)
    have ht := Nat.floor_le (show 0 ≤ (n+1)*p by positivity)
    unfold nearMode m
    constructor <;> linarith
  have hd : 0 < d := by unfold d width;omega
  refine ⟨accept_le hp hq hm hn hk (d:=d) ?_ ?_, conditional_law _ _ _ _ _ hp hq hn hd⟩
  · have := width_lower (v:=variance n p)
    unfold d
    linarith
  have hi : j*d ≤ index k m := Nat.div_mul_le_self _ _
  exact le_trans (by exact_mod_cast hi) (index_le k m)

theorem committed_step {x y a b r e s : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ e)
    (ha : 101*e < |a|) (hb : 101*e < |b|) (hu : 0 ≤ r) (hr : r ≤ 0.0321)
    (ht : |a| + e < r*(|b|-e)) (hs : |s| = 1) (hsb : 0 < s*b) :
    let α := 2/max |x| |y|
    100*e < |x| ∧ 100*e < |y| ∧ 0 < s*y ∧
    0.9989 < 1/(1+(x/y)^2) ∧
    0 < α ∧ s-α*y = -s ∧ (α*x)^2+(α*y)^2 < (9/4)^2 ∧
    99/100*(x^2+y^2) < y^2 := by
  obtain ⟨hp,hq,hc,_,hyb⟩ := gate hx hy ha hb hu ht
  have hv : 0<s*y := by
    have hh : 0 < s*y*b^2 := by
      rw [show s*y*b^2=(s*b)*(y*b) by ring]
      exact mul_pos hsb hyb
    exact pos_of_mul_pos_left hh (sq_nonneg _)
  have hh := Learning.detent_move (a:=x) hs hv
    (lt_trans hc (show r < 1/10 by linarith)) (show (0:ℝ)<1 by norm_num)
  refine ⟨hp,hq,hv,protection (hc.trans_le hr),?_⟩
  simpa only [mul_one] using hh

theorem sufficient (p : Plan) (d : Device) (k : ℕ)
    (h : crossing p d ≤ k) :
    total p < unitCap p ∧ frames p < frameCap p ∧
    total p*capacity d + controller p + (240*units p+3)*P + 36*R + 1 + 4*R <
      k*(activation-M) ∧
    ∀ j < crossing p d, j*(activation-M) ≤ supply p d := by
  have hp := paid_schedule p
  exact ⟨hp.1,hp.2.1,(wide_supply p d).1.trans ((crossing_strict p d k).mpr h),
    fun j hj => le_of_not_gt fun h' => not_le.mpr hj ((crossing_strict p d j).mp h')⟩

theorem recovery_bound {q : ℕ → ℝ} {a s : ℝ}
    (ha : 1-0.0001-0.51^18-0.0005/4 ≤ a) (hq : a ≤ q 0)
    (hs : 0 ≤ s) (hstep : ∀ i, q i*s ≤ q (i+1)) (n : ℕ) :
    0.99976955*s^n ≤ q n ∧
    (0.79 ≤ s → 0.706 < q 1) ∧ (0.91 ≤ s → 0.86 < q 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := setup_threshold (a:=a) (by linarith)
  have hh : a*s ≤ q 1 := by simpa using powered hq hs hstep 1
  refine ⟨powered (h₁.le.trans hq) hs hstep n,?_,?_⟩
  · intro h
    exact h₂.trans_le ((mul_le_mul_of_nonneg_left h (by linarith)).trans hh)
  intro h
  exact h₃.trans_le ((mul_le_mul_of_nonneg_left h (by linarith)).trans hh)

end RenewableSelfRevision.Report
