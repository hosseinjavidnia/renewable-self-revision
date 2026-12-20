import RenewableSelfRevision.Renewal.Inlet
import Mathlib.Data.Real.Basic

noncomputable section
namespace RenewableSelfRevision.Exchange
open scoped Classical
open RenewableSelfRevision.Renewal

/-- true is split 0 or the transfer action, false is split 1 or no transfer. -/
def high (r B : ℕ) (e : Bool) : ℕ := if e then 3*r+B else 2*r+B
def low (r : ℕ) (e : Bool) : ℕ := if e then 0 else r

def atGuard (r B C : ℕ) (e a : Bool) := bothPaid (high r B e) (low r e) C r a

def afterH (H C r : ℕ) (a : Bool) := H - C - (if a then 2*r else 0) - r
def afterL (L r : ℕ) (a : Bool) := L + (if a then r else 0) - r
def residual (r B C : ℕ) (e : Bool) : ℕ := if e then B-C else r+B-C

variable {B r C W H L : ℕ}

theorem loaded (e : Bool) : high r B e + low r e = 3*r+B := by
  cases e <;> simp [high,low]
  omega

theorem routing (hr : B < r) (hc : C ≤ B) (e a : Bool) :
    atGuard r B C e a ↔ a = e := by
  cases e <;> cases a <;> simp [atGuard,bothPaid,high,low] <;> omega

theorem affordable (hc : C ≤ B) (a : Bool) : bothPaid (3*r+B) r C r a := by
  cases a <;> simp [bothPaid] <;> omega

theorem guard_balance {a : Bool} (h : bothPaid H L C r a) :
    H + L = C + (if a then r else 0) + r + r + afterH H C r a + afterL L r a := by
  cases a <;> simp [bothPaid,afterH,afterL] at * <;> omega

theorem funded (hr : B < r) (hc : C ≤ B) (e : Bool) :
    atGuard r B C e e ∧ afterH (high r B e) C r e = residual r B C e ∧
    afterL (low r e) r e = 0 ∧
    3*r+B = C + (if e then r else 0) + r + r + residual r B C e := by
  have hp := (routing hr hc e e).2 rfl
  have hh : afterH (high r B e) C r e = residual r B C e := by
    cases e <;> simp [afterH,high,residual] <;> omega
  have hl : afterL (low r e) r e = 0 := by cases e <;> simp [afterL,low]
  exact ⟨hp,hh,hl, by simpa only [hh,hl,loaded,add_zero] using guard_balance hp⟩

theorem storage (hr : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W) (e : Bool) :
    C ≤ high r B e ∧ high r B e ≤ 3*r+B ∧ low r e + r ≤ 3*r+B ∧
    high r B e + low r e + 1 ≤ W ∧ low r e+1 ≤ 3*r+B ∧
    residual r B C e < 3*r+B ∧ (3*r+B)+r ≤ W := by
  cases e <;> simp [high,low,residual] <;> omega

theorem ordinary_probe (hr : B < r) (hc : C ≤ B) (e a : Bool) :
    bothPaid (high r B e) (low r e + 1) C r a ↔ a = e ∨ (r = 1 ∧ e = true) := by
  cases e <;> cases a <;> simp [high,low,bothPaid] <;> omega

/-- End-of-period work decay is mandatory, including after an abundant isolated period. -/
def close (hi member action : Bool) : Option ℕ :=
  let w := if member = hi then 3 - (if action then 2 else 0) else (if action then 1 else 0)
  if (1:ℕ) ≤ w then some 0 else none

def periods (member action : Bool) : ℕ → Option ℕ
  | 0 => some 0
  | n+1 => (periods member action n).bind (fun _ => close (decide (n%2 = 0)) member action)

theorem complementary (member : Bool) (n : ℕ) :
    periods member true n = some 0 ∧ periods member false (n+2) = none := by
  induction n with
  | zero => cases member <;> decide
  | succ n ih =>
    refine ⟨?_, by rw [periods,ih.2]; rfl⟩
    rw [periods,ih.1]
    simp [close]

theorem indispensable (extra : ℕ) :
    bothPaid 3 extra 0 1 false ↔ 1 ≤ extra := by simp [bothPaid]

theorem period_closed :
    bothPaid 3 0 0 1 true ∧ afterH 3 0 1 true = 0 ∧ afterL 0 1 true = 0 := by
  simp [bothPaid,afterH,afterL]

end RenewableSelfRevision.Exchange

