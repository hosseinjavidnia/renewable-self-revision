import RenewableSelfRevision.Predictor.Coins
import RenewableSelfRevision.Predictor.Preparation
import RenewableSelfRevision.Latches.Taylor

noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open RenewableSelfRevision.Predictor Real
variable {r h k d t : ℝ}

/-- None is fatal damage. False is unresolved. True is repaired. -/
def race (r h t : ℝ) : Option Bool → ℝ
  | none => repair h r t
  | some false => noProbeYet r h t
  | some true => repair r h t

theorem race_law (hr : 0 < r) (hh : 0 < h) (ht : 0 ≤ t) : Law (race r h t) := by
  constructor
  · intro j
    match j with
    | none => exact repair_nonneg r hh.le ht
    | some false => exact (exp_pos _).le
    | some true => exact repair_nonneg h hr.le ht
  simp [Fintype.sum_option,race]
  linarith [assay_partition hr hh t]

def seat (d t : ℝ) (i : Bool) := if i then exp (-(d*t)) else 1-exp (-(d*t))

theorem seat_law (hd : 0 ≤ d) (ht : 0 ≤ t) : Law (seat d t) := by
  constructor
  · intro i
    unfold seat
    split
    · exact (exp_pos _).le
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd ht)))
  simp [seat]

def survive (r h t : ℝ) := repair r h t + noProbeYet r h t

def joint (r k h d t : ℝ) (y : Bool × Option Bool × Option Bool) :=
  seat d t y.1 * (race r h t y.2.1 * race k h t y.2.2)

theorem joint_law (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    Law (joint r k h d t) := by
  have hc := seat_law hd ht
  have hx := race_law hr hh ht
  have hy := race_law hk hh ht
  constructor
  · exact fun _ => mul_nonneg (hc.nn _) (mul_nonneg (hx.nn _) (hy.nn _))
  simp only [Fintype.sum_prod_type,joint,←Finset.mul_sum,hc.sum,hx.sum,hy.sum,mul_one]

def onLive (f : Bool → Bool → ℝ) (x : Bool × Option Bool × Option Bool) :=
  match x with
  | (true,some a,some b) => f a b
  | _ => 0

def shifted (f : Bool → Bool → ℝ) (x : Bool × Option Bool × Option Bool) := onLive f x - 1

theorem live_value (r k h d t : ℝ) (f : Bool → Bool → ℝ) :
    expectation (joint r k h d t) (onLive f) =
    exp (-(d*t)) * (repair r h t*(repair k h t*f true true + noProbeYet k h t*f true false)
      + noProbeYet r h t*(repair k h t*f false true + noProbeYet k h t*f false false)) := by
  unfold expectation joint
  simp only [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp only [seat,if_true,Bool.false_eq_true,if_false,race,onLive,mul_zero,add_zero,zero_add]
  ring

theorem shifted_value (hl : Law (joint r k h d t)) (f : Bool → Bool → ℝ) :
    expectation (joint r k h d t) (shifted f) =
    expectation (joint r k h d t) (onLive f) - 1 := by
  simp only [expectation,shifted,mul_sub,mul_one,Finset.sum_sub_distrib,hl.sum]

def vital (r k h d t : ℝ) := exp (-(d*t)) * survive r h t * survive k h t
def damage (r k h d t : ℝ) :=
  exp (-(d*t)) * survive k h t * (2*repair r h t+3/2*noProbeYet r h t)

theorem exact_means (hl : Law (joint r k h d t)) :
    expectation (joint r k h d t) (onLive (fun _ _ => 1)) = vital r k h d t ∧
    expectation (joint r k h d t) (shifted (fun _ _ => 2)) = 2*vital r k h d t-1 ∧
    expectation (joint r k h d t) (shifted (fun a _ => if a then 2 else 3/2)) =
      damage r k h d t-1 ∧
    expectation (joint r k h d t) (shifted (fun _ b => if b then 2 else 3/2)) =
      damage k r h d t-1 ∧
    expectation (joint r k h d t) (onLive (fun a b => if a && b then 1 else 0)) =
      exp (-(d*t)) * repair r h t * repair k h t := by
  simp only [shifted_value hl,live_value,vital,damage,survive]
  norm_num
  all_goals repeat' apply And.intro
  all_goals ring

end RenewableSelfRevision.Latches
