import RenewableSelfRevision.Markov.Payments

/-! Symmetric unit steps. Positive increments are withdrawals. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law
open scoped Classical

def Q : Law Unit Bool where
  dest _ _ := ()
  p _ _ := 1/2
  nn _ _ := by norm_num
  total _ := by norm_num
  reach i j := by cases i; cases j; exact .refl

def Y (_ : Unit) (a : Bool) : ℝ := if a then 1 else -1

def mass (b N : ℝ) (n : ℕ) :=
  Q.expect n () (fun w => if Reserve.safe N 0 (w.map (Y ())) then
    Real.exp (b * (Q.accumulated Y () w) / N) else 0)

theorem sum_eq (w : List Bool) :
    Q.accumulated Y () w = (w.map (Y ())).sum := by
  induction w with
  | nil => simp [accumulated]
  | cons a w ih => rw [accumulated,List.map_cons,List.sum_cons,← ih]

theorem centered (i : Unit) : Q.row Y i = 0 := by
  norm_num [row,Q,Y]

end RenewableSelfRevision.RobinPass
