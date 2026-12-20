import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
Physical paths for the two-store experiment. The state records the two deficits
from full stock. The input letters are attempted transactions including spills.
A word counts only if it never leaves the region i+j ≤ capacity.
-/
namespace RenewableSelfRevision.Triangle

inductive Act where
  | takeL | takeR | addL | addR
  deriving DecidableEq, Repr

open Act

abbrev State := ℕ × ℕ
def full : State := (0,0)
def Valid (b : ℕ) (s : State) : Prop := s.1+s.2 ≤ b

instance (b : ℕ) (s : State) : Decidable (Valid b s) := by unfold Valid; infer_instance

def step (s : State) : Act → State
  | takeL => (s.1+1,s.2)
  | takeR => (s.1,s.2+1)
  | addL  => (s.1-1,s.2)
  | addR  => (s.1,s.2-1)

def swap : Act → Act
  | takeL => takeR
  | takeR => takeL
  | addL => addR
  | addR => addL

/-- The signed mark is twice the change indicator minus one. -/
def mark (second : Bool) : Act → ℤ
  | takeL => 1
  | takeR => if second then -1 else 1
  | addL => -1
  | addR => if second then 1 else -1

def sumH (second : Bool) (w : List Act) : ℤ := (w.map (mark second)).sum

def spill (s : State) : Act → ℕ
  | addL => if s.1 = 0 then 1 else 0
  | addR => if s.2 = 0 then 1 else 0
  | _ => 0

def lost (s : State) : List Act → ℕ
  | [] => 0
  | a::w => spill s a + lost (step s a) w

def finish (s : State) : List Act → State
  | [] => s
  | a::w => finish (step s a) w

def survives (b : ℕ) (s : State) : List Act → Prop
  | [] => Valid b s
  | a::w => Valid b s ∧ survives b (step s a) w

def total (s : State) : ℤ := (s.1:ℤ)+s.2

@[simp] theorem sumH_cons (d : Bool) (a : Act) (w : List Act) :
    sumH d (a::w) = mark d a + sumH d w := by simp [sumH]

theorem balance_one (s : State) (a : Act) :
    total (step s a) = total s + mark false a + spill s a := by
  cases a <;> simp [step, total, spill, mark] <;> (try split_ifs) <;> omega

/-- The balance holds even for the unfiltered word, with clipping at full stock. -/
theorem signed_balance (s : State) (w : List Act) :
    sumH false w = total (finish s w) - total s - lost s w := by
  induction w generalizing s with
  | nil => simp [sumH, finish, lost]
  | cons a w ih =>
    rw [sumH_cons, finish, lost, ih (step s a)]
    have := balance_one s a
    omega

theorem terminal_valid {b : ℕ} {s : State} {w : List Act} (h : survives b s w) :
    Valid b (finish s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem current_spill_bound {b k : ℕ} {w : List Act} (h : survives b full w)
    (hc : -(k:ℤ) ≤ sumH false w) : lost full w ≤ b+k := by
  have t := terminal_valid h
  rw [signed_balance full w] at hc
  change _ ≤ total (finish full w) - ((0:ℤ) + 0) - _ at hc
  unfold Valid at t
  unfold total at hc
  omega

theorem no_loss_window {b k : ℕ} {w : List Act} (h : survives b full w)
    (hz : lost full w = 0) (hk : b ≤ k) : |sumH false w| ≤ (k:ℤ) := by
  have t := terminal_valid h
  rw [signed_balance full w, hz, abs_le]
  have z : total full = 0 := by rfl
  rw [z]
  unfold Valid at t
  unfold total
  omega

@[simp] theorem swap_twice (a : Act) : swap (swap a) = a := by cases a <;> rfl

theorem step_swap (s : State) (a : Act) :
    step s.swap (swap a) = (step s a).swap := by cases a <;> rfl

theorem swap_sign (a : Act) : mark true (swap a) = -mark true a := by
  cases a <;> decide

theorem swap_total (w : List Act) : sumH true (w.map swap) = -sumH true w := by
  induction w with
  | nil => simp [sumH]
  | cons a w ih =>
    rw [List.map_cons, sumH_cons, swap_sign, ih, sumH_cons]
    omega

theorem swap_live (b : ℕ) (s : State) (w : List Act) :
    survives b s.swap (w.map swap) ↔ survives b s w := by
  induction w generalizing s with
  | nil => simp [survives,Valid,add_comm]
  | cons a w ih =>
    rw [List.map_cons, survives, survives, step_swap, ih]
    simp [Valid, add_comm]

theorem sumH_append (d : Bool) (w v : List Act) :
    sumH d (w ++ v) = sumH d w + sumH d v := by simp [sumH]

theorem survives_append (b : ℕ) (s : State) (w v : List Act) :
    survives b s (w ++ v) ↔ survives b s w ∧ survives b (finish s w) v := by
  induction w generalizing s with
  | nil =>
    simp only [List.nil_append, survives, finish]
    cases v <;> simp [survives]
  | cons a w ih =>
    rw [List.cons_append,survives,survives,finish,ih,and_assoc]

theorem join_equal_current {b : ℕ} {w v : List Act} (h : survives b full w)
    (g : survives b full v) (hr : finish full w = full) (he : sumH true w = sumH true v) :
    survives b full (w ++ v.map swap) ∧ sumH true (w ++ v.map swap) = 0 := by
  rw [survives_append, hr, sumH_append, swap_total, he]
  exact ⟨⟨h, (swap_live b full v).mpr g⟩, by omega⟩

end RenewableSelfRevision.Triangle
