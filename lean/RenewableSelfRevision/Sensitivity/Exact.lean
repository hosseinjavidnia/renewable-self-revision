import RenewableSelfRevision.Sensitivity.Routed
import Mathlib.RingTheory.Real.Irrational

/-! An actual unit-mark process where imposing a zero-width window before
the time limit would give the wrong answer even at zero price. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity.Exact
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology Classical

def r := √2 - 1
theorem irr : Irrational r := by simpa [r] using irrational_sqrt_two.sub_natCast 1

def Q : Law Unit Bool where
  dest := fun _ _ => ()
  p := fun _ a => if a then r else 1-r
  nn := by
    intro i a
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h' := Real.sqrt_nonneg 2
    cases a <;> simp [r]
    nlinarith
  total := fun _ => by simp
  reach := fun i j => by cases i; cases j; exact .refl

def mark (_ : Unit) (a : Bool) : ℝ := if a then 1 else 0
def P := ofLaw Q

theorem usual : rate P mark () 0 = r := by
  rw [rate,tilt_zero,P,localMean_ofLaw]
  have h : Q.row mark = fun _ => r := by
    funext i
    simp [Q,row,mark]
  rw [h,mean_constant]

theorem impossible (w : List Bool) (hw : 0 < w.length) :
    ¬ window P mark () r 0 w := by
  have ht : total P mark () w = (w.count true : ℝ) := by
    clear hw
    induction w with
    | nil => simp [total,accumulated]
    | cons a w ih =>
      change mark () a + total P mark () w = _
      rw [ih,List.count_cons]
      cases a <;> simp [mark,add_comm]
  unfold window
  rw [ht,mul_zero,abs_nonpos_iff,sub_eq_zero]
  exact (irr.natCast_mul hw.ne').ne_nat (w.count true) |>.symm

theorem wrong_order :
    frontier P () (fun _ _ => True) (window P mark () r) = 0 ∧
    timeRate (P.mass () (window P mark () r 0)) = ⊥ := by
  constructor
  · have hh := unrestricted_frontier P mark () 0 _ (selects_center P mark () 0)
    rw [usual,base,zero_mul,sub_zero,P,pressure_ofLaw_zero,EReal.coe_zero] at hh
    exact hh
  · apply le_bot_iff.mp
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hz : P.mass () (window P mark () r 0) n = 0 := by
      rw [mass,sum_filter]
      exact sum_eq_zero fun w hw => if_neg (impossible w
        (((mem_histories ..).mp hw).symm ▸ hn))
    simp [hz,Upper.rateOf]

end RenewableSelfRevision.Sensitivity.Exact
