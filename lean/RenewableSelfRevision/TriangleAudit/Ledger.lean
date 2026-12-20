import RenewableSelfRevision.Triangle.Physical

/-!
# An auxiliary energy ledger for the two-store comparison

This is an explicit witness for the auxiliary supply assumption, in the
same units as the packet stores. In each successful slot both designs
receive three external work units. Serving the selected station costs
one unit, changing its bearer costs one more. A local debit contributes
to that service. A deposit requires one extra unit from the external
supply. Surplus external work and rejected local receipts go to waste.
-/

namespace RenewableSelfRevision.TriangleAudit
open Triangle Triangle.Act

def debit : Act → ℕ
  | takeL | takeR => 1
  | addL | addR => 0

def receipt : Act → ℕ
  | takeL | takeR => 0
  | addL | addR => 1

def work (d : Bool) (a : Act) := 1 + change d a

def draw (d : Bool) (a : Act) := work d a + receipt a - debit a

def unused (d : Bool) (a : Act) := 3 - draw d a

theorem funded_slot (d : Bool) (a : Act) :
    0 < work d a ∧ debit a ≤ work d a ∧
    draw d a ≤ 3 ∧ draw d a + debit a = work d a + receipt a ∧
    draw d a + unused d a = 3 := by
  cases d <;> cases a <;> decide

def stock (s : State) := s.1+s.2

theorem stock_slot (b : ℕ) (s : State) (a : Act)
    (hs : ready b s) (hp : paid s a) :
    stock s + receipt a = stock (execute b s a) + debit a + spill (deficit b s) a := by
  obtain ⟨hl,hr,_⟩ := hs
  cases a <;> simp only [paid,execute,deficit,spill,stock,debit,receipt] at *
  all_goals (try split_ifs) <;> omega

theorem closed_slot (b : ℕ) (d : Bool) (s : State) (a : Act)
    (hs : ready b s) (hp : paid s a) :
    stock s + 3 = stock (execute b s a) + work d a + unused d a +
      spill (deficit b s) a := by
  have hh := funded_slot d a
  have he := stock_slot b s a hs hp
  omega

def leftover (d : Bool) (w : List Act) := (w.map (unused d)).sum

def output (b : ℕ) (s : State) : List Act → State
  | [] => s
  | a::w => output b (execute b s a) w

theorem closed_history (b : ℕ) (d : Bool) (s : State) (w : List Act)
    (h : operational b s w) :
    stock s + 3 * w.length =
      stock (output b s w) + (w.length + changes d w) + leftover d w +
        lost (deficit b s) w := by
  induction w generalizing s with
  | nil => simp [output,changes,leftover,lost]
  | cons a w ih =>
    obtain ⟨hs,hp,hw⟩ := h
    have hc := closed_slot b d s a hs hp
    have hn := ih _ hw
    have he := (execute_link hs.1 hs.2.1 hp).2.2
    rw [he] at hn
    rw [output,List.length_cons,lost]
    simp only [changes,leftover,List.map_cons,List.sum_cons,work] at *
    omega

/-- Two local bearer identities. Changing the active bearer is charged
even if a simultaneous receipt spills. -/
def update (d : Bool) (r : Bool × Bool) (a : Act) : Bool × Bool :=
  if change d a = 0 then r else
    match a with
    | takeL | addL => (!r.1,r.2)
    | takeR | addR => (r.1,!r.2)

theorem change_iff (d : Bool) (r : Bool × Bool) (a : Act) :
    change d a = 1 ↔ update d r a ≠ r := by
  rcases r with ⟨r,s⟩
  cases d <;> cases r <;> cases s <;> cases a <;> decide

def switches (d : Bool) (r : Bool × Bool) : List Act → ℕ
  | [] => 0
  | a::w => (if update d r a = r then 0 else 1) + switches d (update d r a) w

theorem counted_switches (d : Bool) (r : Bool × Bool) (w : List Act) :
    switches d r w = changes d w := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [switches,ih]
    simp only [changes,List.map_cons,List.sum_cons]
    congr 1
    split_ifs with h
    · have hh : change d a ≠ 1 := fun e => (change_iff d r a).mp e h
      have hb : change d a ≤ 1 := by cases d <;> cases a <;> decide
      omega
    · exact ((change_iff d r a).mpr h).symm

end RenewableSelfRevision.TriangleAudit

