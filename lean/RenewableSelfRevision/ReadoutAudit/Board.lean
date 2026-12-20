import RenewableSelfRevision.ReadoutAudit.Rival
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}


structure Board (d : Desk i n ε α τ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (r : X → Bool) (A : Type) where
  port : X → Port d ν r A
  alternative : X → Option A → Other i ν X

namespace Board
variable (W : Board d ν r A)

abbrev State (X : Type) := X × Option Bool

def flag (r : X → Bool) (s : State X) := select r s.1

def terminal : Decision (State X) (Option A) where
  choice _ := none
  next s a u := match s.2 with
    | none => if u = (s.1,none) then 1 else 0
    | some y => if u.2 = none then (W.port s.1).row y a u.1 else 0
  nn := by
    intro s a u
    split
    · split <;>norm_num
    split
    · exact Port.nonneg ..
    exact le_rfl

def setup : Decision (State X) (Option A) where
  choice _ := none
  next s a u := if r s.1 ∧ a = none then
    match u.2 with
    | none => 0
    | some y => if u.1 = s.1 then (W.port s.1).denom y / 2 else 0
    else if u.2 = none then (W.alternative s.1 a).row u.1 else 0
  nn := by
    intro s a u
    split
    · split
      · exact le_rfl
      split
      · exact div_nonneg (Port.pos ..).le (by norm_num)
      exact le_rfl
    split
    · exact measureReal_nonneg
    exact le_rfl

variable (s : State X) (a : Option A)

theorem final (x : X) (y : Bool) (f : State X → ℝ) :
    W.terminal.leaf f (x,some y) a =
      ∑ z, (W.port x).row y a z * f (z,none) := by
  simp [leaf,terminal,Fintype.sum_prod_type]

theorem selected (x : X) (y : Bool) (t : X → Bool) :
    W.terminal.leaf (flag t) (x,some y) a = (W.port x).score y a t := by
  rw [W.final]
  exact (W.port x).selected y a t

theorem unit (x : X) (y : Bool) :
    W.terminal.leaf 1 (x,some y) a = (W.port x).score y a (fun _ => true) := by
  rw [W.final]
  simpa using (W.port x).total y a

theorem identity (x : X) (f : State X → ℝ) : W.terminal.truthful f (x,none) = f (x,none) := by
  simp [truthful,leaf,terminal]

theorem opened (f : State X → ℝ) (hr : r s.1) :
    W.setup.truthful f s =
      ∑ y, (W.port s.1).denom y / 2 * f (s.1,some y) := by
  simp [truthful,leaf,setup,hr,Fintype.sum_prod_type,ite_mul]

theorem diverted (f : State X → ℝ) (h : ¬ (r s.1 ∧ a = none)) :
    W.setup.leaf (W.terminal.truthful f) s a =
      ∑ x, (W.alternative s.1 a).row x * f (x,none) := by
  simp [leaf,setup,h,Fintype.sum_prod_type,W.identity]

theorem ceiling (h : ¬ (r s.1 ∧ a = none)) :
    W.setup.leaf (W.terminal.truthful 1) s a ≤ material i := by
  rw [W.diverted s a _ h]
  simpa using (W.alternative s.1 a).upper

end Board
end RenewableSelfRevision.ReadoutAudit

