import RenewableSelfRevision.Paired.Offers
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The correlated experiment uses the same two deficits from full stock as the
four-offer walk. A joint deposit may spill at either store or at both.
The accounting relation between D and E holds on every surviving word.
-/
noncomputable section
namespace RenewableSelfRevision.Paired

open JointOffer
open Triangle (State full Valid)

def jointStep (s : State) : JointOffer → State
  | takeL => (s.1 + 1, s.2)
  | takeR => (s.1, s.2 + 1)
  | takeBoth => (s.1 + 1, s.2 + 1)
  | addL => (s.1 - 1, s.2)
  | addR => (s.1, s.2 - 1)
  | addBoth => (s.1 - 1, s.2 - 1)

def jointSpill (s : State) : JointOffer → ℝ × ℝ
  | addL => (if s.1 = 0 then 1 else 0, 0)
  | addR => (0, if s.2 = 0 then 1 else 0)
  | addBoth => (if s.1 = 0 then 1 else 0, if s.2 = 0 then 1 else 0)
  | _ => (0, 0)

def jointFinish (s : State) : List JointOffer → State
  | [] => s
  | a :: w => jointFinish (jointStep s a) w

def jointSurvives (b : ℕ) (s : State) : List JointOffer → Prop
  | [] => Valid b s
  | a :: w => Valid b s ∧ jointSurvives b (jointStep s a) w

def jointSpills (s : State) : List JointOffer → ℝ × ℝ
  | [] => 0
  | a :: w => jointSpill s a + jointSpills (jointStep s a) w

def jointNet (w : List JointOffer) : ℝ × ℝ := (w.map jointDebit).sum

def jointCount (isE : Bool) (w : List JointOffer) : ℝ := (w.map (jointRevision isE)).sum

def jointStocks (b : ℕ) (w : List JointOffer) : ℕ × ℕ :=
  (b - (jointFinish full w).1, b - (jointFinish full w).2)

def jointDeficits (s : State) : ℝ × ℝ := (s.1, s.2)

private theorem balance_step (s : State) (a : JointOffer) :
    jointDeficits (jointStep s a) = jointDeficits s + jointDebit a + jointSpill s a := by
  obtain ⟨i, j⟩ := s
  cases a <;> cases i <;> cases j <;> apply Prod.ext <;>
    norm_num [jointDeficits, jointStep, jointDebit, jointSpill]

/-- Before imposing readiness, the offered debit plus rejected deposits
equals the change in each deficit. -/
theorem joint_balance (s : State) (w : List JointOffer) :
    jointDeficits (jointFinish s w) = jointDeficits s + jointNet w + jointSpills s w := by
  induction w generalizing s with
  | nil => simp [jointFinish, jointNet, jointSpills]
  | cons a w ih =>
    rw [jointFinish, ih, balance_step, jointSpills]
    simp only [jointNet, List.map_cons, List.sum_cons]
    ac_rfl

/-- The two counts together determine a linear combination of net debits. -/
theorem joint_count_balance (w : List JointOffer) :
    3 * (2 * jointCount false w - w.length) + (2 * jointCount true w - w.length) =
      4 * (jointNet w).1 - 2 * (jointNet w).2 := by
  induction w with
  | nil => simp [jointCount, jointNet]
  | cons a w ih =>
    have h : 3 * (2 * jointRevision false a - 1) + (2 * jointRevision true a - 1) =
        4 * (jointDebit a).1 - 2 * (jointDebit a).2 := by
      cases a <;> norm_num [jointRevision, jointDebit]
    simp only [jointCount, jointNet, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add] at ih ⊢
    linarith only [h, ih]

theorem joint_terminal {b : ℕ} {s : State} {w : List JointOffer}
    (h : jointSurvives b s w) : Valid b (jointFinish s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

/-- The identity checked on terminal stocks, rejection counts and revision
counts in each paired history. Both stores start full. -/
theorem joint_accounting {b : ℕ} {w : List JointOffer} (h : jointSurvives b full w) :
    3 * (2 * jointCount false w - w.length) + (2 * jointCount true w - w.length) =
      4 * ((b : ℝ) - (jointStocks b w).1 - (jointSpills full w).1) -
      2 * ((b : ℝ) - (jointStocks b w).2 - (jointSpills full w).2) := by
  have hv := joint_terminal h
  unfold Valid at hv
  have hl : (jointFinish full w).1 ≤ b := by omega
  have hr : (jointFinish full w).2 ≤ b := by omega
  have hx := congrArg Prod.fst (joint_balance full w)
  have hy := congrArg Prod.snd (joint_balance full w)
  simp only [jointDeficits, Prod.fst_add, Prod.snd_add, full, Nat.cast_zero, zero_add] at hx hy
  rw [joint_count_balance]
  simp only [jointStocks, Nat.cast_sub hl, Nat.cast_sub hr]
  unfold full
  rw [hx, hy]
  ring

/-- Two length-three histories from full stock have zero net offered debit
at both stores, yet E counts no revision in the first and all three in the second. -/
theorem ruleE_equal_net {b : ℕ} (h : 2 ≤ b) :
    let v := [takeBoth, addL, addR]
    let w := [addBoth, takeL, takeR]
    jointSurvives b full v ∧ jointSurvives b full w ∧
    jointNet v = 0 ∧ jointNet w = 0 ∧
    jointCount true v = 0 ∧ jointCount true w = 3 := by
  norm_num [jointSurvives, full, Valid, jointStep, jointNet, jointDebit,
    jointCount, jointRevision, Prod.ext_iff]
  omega

end RenewableSelfRevision.Paired
