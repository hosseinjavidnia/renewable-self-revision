import Std

/-!
Physical integer funding. The forward definition enforces pay-before-receipt
and an upper wall at each step. The reverse calculation has no input stock.
-/
set_option autoImplicit false
namespace RenewableSelfRevision.Renewal

structure Transaction where
  debit : Nat
  receipt : Nat
  deriving Repr, DecidableEq

/-- Full lower and upper guards. A receipt above capacity spills. -/
def Feasible (capacity target : Nat) : Nat → List Transaction → Prop
  | stock, [] => stock ≤ capacity ∧ target ≤ stock
  | stock, a :: tail =>
      stock ≤ capacity ∧ a.debit ≤ stock ∧
        Feasible capacity target (min capacity (stock - a.debit + a.receipt)) tail

/-- Minimum incoming stock if there is enough storage. -/
def need (target : Nat) : List Transaction → Nat
  | [] => target
  | a :: tail => a.debit + (need target tail - a.receipt)

/-- Largest incoming-stock requirement over all suffixes, including empty. -/
def requiredCapacity (target : Nat) : List Transaction → Nat
  | [] => target
  | a :: tail => max (need target (a :: tail)) (requiredCapacity target tail)

theorem need_le_requiredCapacity (target : Nat) (word : List Transaction) :
    need target word ≤ requiredCapacity target word := by
  cases word with
  | nil => exact Nat.le_refl _
  | cons a tail => exact Nat.le_max_left _ _

/-- A finite word is fundable iff its initial and all suffix guards are met. -/
theorem feasible_iff (capacity target stock : Nat) (word : List Transaction) :
    Feasible capacity target stock word ↔
      stock ≤ capacity ∧ need target word ≤ stock ∧ requiredCapacity target word ≤ capacity := by
  induction word generalizing stock with
  | nil =>
    simp only [Feasible, need, requiredCapacity]
    omega
  | cons a tail ih =>
    have h := need_le_requiredCapacity target tail
    rw [Feasible, ih, requiredCapacity, need]
    omega

theorem full_iff (capacity target : Nat) (word : List Transaction) :
    Feasible capacity target capacity word ↔ requiredCapacity target word ≤ capacity := by
  have h := need_le_requiredCapacity target word
  rw [feasible_iff]
  omega

/-- A step followed by a fresh readout activation and a fuel-only refill.
No other debit or receipt occurs in this window. A full endpoint fixes
the number of *admitted* unit inputs, because inputs are disabled at the wall. -/
def MonitorWindow (capacity slots debit overhead admitted : Nat) : Prop :=
  debit ≤ capacity ∧ overhead ≤ capacity - debit ∧ admitted ≤ slots ∧
  capacity - debit - overhead + admitted = capacity

theorem monitorWindow_iff (capacity slots debit overhead admitted : Nat) :
    MonitorWindow capacity slots debit overhead admitted ↔
      debit + overhead ≤ capacity ∧ debit + overhead ≤ slots ∧ admitted = debit + overhead := by
  unfold MonitorWindow
  omega

/-- Per-window work and monitor resources over a list of paid steps.
This statement deliberately excludes time, hardware renewal and guards. -/
theorem windows_iff (capacity slots overhead : Nat) (debits : List Nat) :
    (∀ d ∈ debits, ∃ inputs, MonitorWindow capacity slots d overhead inputs) ↔
      (∀ d ∈ debits, d + overhead ≤ min capacity slots) := by
  constructor
  · intro h d hd
    obtain ⟨inputs, hinputs⟩ := h d hd
    rw [monitorWindow_iff] at hinputs
    omega
  · intro h d hd
    specialize h d hd
    refine ⟨d + overhead, ?_⟩
    rw [monitorWindow_iff]
    omega

/-- A future receipt cannot pay a present debit. -/
example : ¬ Feasible 1 1 0 [⟨1, 1⟩] := by
  rw [feasible_iff]
  decide

/-- The last unit can finance an opening whose output replaces it. -/
example : Feasible 1 1 1 [⟨1, 1⟩] := by
  rw [full_iff]
  decide

/-- Starting full and having a nonnegative net balance do not suffice. -/
example : ¬ Feasible 1 0 1 [⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩] := by
  rw [full_iff]
  decide

/-- Promotion, service and mechanical renewal can exhaust startup work. -/
example : Feasible 4 0 4 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] ∧
    ¬ Feasible 4 1 4 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] := by
  rw [full_iff, full_iff]
  decide

end RenewableSelfRevision.Renewal
