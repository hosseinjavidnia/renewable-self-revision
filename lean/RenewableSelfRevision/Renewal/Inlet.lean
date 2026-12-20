import Std

/-! Payment precedes production. The inlet and the two member stores
in the exchange device are separate physical accounts. -/
set_option autoImplicit false
namespace RenewableSelfRevision.Renewal

/-- Raw capture becomes one pellet only after completed duty. -/
def produce (capture delivered : Bool) : Nat := if capture && delivered then 1 else 0

def endStock (cap stock draw gross : Nat) := min cap (stock - draw + gross)

def spill (cap stock draw gross : Nat) := stock - draw + gross - cap

theorem inlet_balance {cap stock draw gross : Nat} (h : draw ≤ stock) :
    stock + gross = draw + endStock cap stock draw gross + spill cap stock draw gross := by
  unfold endStock spill
  omega

/-- A new pellet fits after a powered withdrawal. -/
theorem fresh_fits {cap stock : Nat} (paid : 1 ≤ stock) (bounded : stock ≤ cap) :
    endStock cap stock 1 1 = stock ∧ spill cap stock 1 1 = 0 := by
  unfold endStock spill
  omega

/-- For a powered return, even without production there may be inherited stock. -/
theorem payable_after_power {cap stock : Nat} (paid : 1 ≤ stock) (bounded : stock ≤ cap)
    (capture delivered : Bool) :
    1 ≤ endStock cap stock 1 (produce capture delivered) ↔
      2 ≤ stock ∨ (capture = true ∧ delivered = true) := by
  cases capture <;> cases delivered <;> simp [endStock, produce] <;> omega

/-- An empty inlet must bypass. A new receipt can make the next call fundable. -/
theorem restored_after_empty {cap : Nat} (h : 0 < cap) (capture delivered : Bool) :
    1 ≤ endStock cap 0 0 (produce capture delivered) ↔
      capture = true ∧ delivered = true := by
  cases capture <;> cases delivered <;> simp [endStock, produce] <;> omega

/-- Count a paid prefix on the high member, the optional transfer, then
the ordered high and low maintenance debits. On failure these guards do
not undo earlier charges. -/
def bothPaid (high low bill r : Nat) (transfer : Bool) : Prop :=
  bill ≤ high ∧
  (if transfer then
      2*r ≤ high - bill ∧ r ≤ high - bill - 2*r ∧ r ≤ low + r
    else r ≤ high - bill ∧ r ≤ low)

theorem first_split (K bill : Nat) (hb : bill ≤ K) (transfer : Bool) :
    let B := 2*K + 2
    let r := B + 1
    bothPaid (3*r+B) 0 bill r transfer ↔ transfer = true := by
  cases transfer <;> simp [bothPaid] <;> omega

theorem second_split (K bill : Nat) (hb : bill ≤ K) (transfer : Bool) :
    let B := 2*K + 2
    let r := B + 1
    bothPaid (2*r+B) r bill r transfer ↔ transfer = false := by
  cases transfer <;> simp [bothPaid] <;> omega

theorem exchange_residuals (K bill : Nat) (hb : bill ≤ K) :
    let B := 2*K + 2
    let r := B + 1
    (3*r+B-bill-2*r-r = B-bill) ∧ (2*r+B-bill-r = r+B-bill) ∧
    3*r+B = (2*r+B)+r ∧
    3*r+B = bill + 3*r + (B-bill) ∧
    3*r+B = bill + 2*r + (r+B-bill) := by
  dsimp
  omega

end RenewableSelfRevision.Renewal
