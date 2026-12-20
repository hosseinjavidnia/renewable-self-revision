/-!
Material units in the one-wall reaction law. The state projects out work,
type and controller registers. Other guards may further restrict these steps.
The loss of the active constructor is included as a terminal export.
-/
set_option autoImplicit false
namespace RenewableSelfRevision.Renewal.Material

structure Holding where
  active : Bool
  staged : Bool
  apparatus : Bool
  pocket : Bool

inductive Event
  | copy | load | probe | quench | discard | promote | renew | close
  | decay | lose | other

open Event

def admitted (s : Holding) (e : Event) : Bool :=
  s.active && match e with
  | copy => !s.staged && s.apparatus
  | load => s.staged && s.apparatus && !s.pocket
  | probe => s.staged && s.apparatus && s.pocket
  | quench => s.pocket
  | Event.discard => s.staged
  | promote => s.staged && s.apparatus
  | renew => !s.apparatus
  | close | decay => s.apparatus
  | lose | other => true

def act (s : Holding) (e : Event) : Holding :=
  match e with
  | copy => { s with staged := true }
  | load => { s with pocket := true }
  | probe | quench | close => { s with pocket := false }
  | Event.discard => { s with staged := false, pocket := false }
  | promote => ⟨true, false, false, false⟩
  | renew => { s with apparatus := true, pocket := false }
  | decay => { s with apparatus := false }
  | lose => { s with active := false }
  | other => s

def held (s : Holding) : Nat :=
  s.active.toNat + s.staged.toNat + s.apparatus.toNat + s.pocket.toNat

def incoming : Event → Nat
  | copy | load | renew => 1
  | _ => 0

def outgoing (s : Holding) : Event → Nat
  | probe | quench | decay | lose => 1
  | Event.discard => 1 + s.pocket.toNat
  | promote => 2 + s.pocket.toNat
  | renew | close => s.pocket.toNat
  | _ => 0

theorem balance (s : Holding) (e : Event) (h : admitted s e) :
    held s + incoming e = held (act s e) + outgoing s e := by
  obtain ⟨a,b,c,d⟩ := s
  cases e <;> cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | contradiction

def legal : Holding → List Event → Prop
  | _, [] => True
  | s, e::rest => admitted s e = true ∧ legal (act s e) rest

def finish : Holding → List Event → Holding
  | s, [] => s
  | s, e::rest => finish (act s e) rest

def exports : Holding → List Event → Nat
  | _, [] => 0
  | s, e::rest => outgoing s e + exports (act s e) rest

theorem history_balance (s : Holding) (word : List Event) (h : legal s word) :
    held s + (word.map incoming).sum = held (finish s word) + exports s word := by
  induction word generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have h₁ := balance s e h.1
    have h₂ := ih (act s e) h.2
    rw [List.map_cons, List.sum_cons, finish, exports]
    omega

/-- A loaded pocket emptied on rebuilding exports its substrate. -/
example : let s : Holding := ⟨true, true, true, false⟩
          let w := [load, decay, renew]
          legal s w ∧ exports s w = 2 ∧ (finish s w).pocket = false := by
  exact ⟨⟨rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

end RenewableSelfRevision.Renewal.Material
