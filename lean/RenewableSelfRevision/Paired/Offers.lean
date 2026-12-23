import RenewableSelfRevision.Triangle.Rules
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two offer laws in the paired experiment. Debits are positive for
withdrawals. Every mark is counted on the offer, even if a deposit spills. -/

noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle

/-- Linear projection of the two spill counts, before scaling by capacity/time. -/
def project (w u : ℝ × ℝ) : ℝ := w.1 * u.1 + w.2 * u.2

def fourDebit : Act → ℝ × ℝ
  | .takeL => (1, 0)
  | .takeR => (0, 1)
  | .addL => (-1, 0)
  | .addR => (0, -1)

/-- Recover the binary indicator from the signed mark of A (false) or B (true). -/
def fourRevision (second : Bool) (a : Act) : ℝ := ((mark second a : ℝ) + 1) / 2

def fourWeights (second : Bool) : ℝ × ℝ := (1/2, if second then -(1/2) else 1/2)

/-- Rule C reverses A on a flip, with probability 1/4 independently of the offer. -/
def noisyRevision (a : Act) (flip : Bool) : ℝ :=
  if flip then 1 - fourRevision false a else fourRevision false a

inductive JointOffer where
  | takeL | takeR | takeBoth | addL | addR | addBoth
  deriving DecidableEq, Repr

def jointDebit : JointOffer → ℝ × ℝ
  | .takeL => (1, 0)
  | .takeR => (0, 1)
  | .takeBoth => (1, 1)
  | .addL => (-1, 0)
  | .addR => (0, -1)
  | .addBoth => (-1, -1)

/-- D counts a left or joint withdrawal and a right-only deposit.
E counts individual withdrawals and a joint deposit. -/
def jointRevision (isE : Bool) : JointOffer → ℝ
  | .takeL => 1
  | .takeR => if isE then 1 else 0
  | .takeBoth => if isE then 0 else 1
  | .addL => 0
  | .addR => if isE then 0 else 1
  | .addBoth => if isE then 1 else 0

end RenewableSelfRevision.Paired
