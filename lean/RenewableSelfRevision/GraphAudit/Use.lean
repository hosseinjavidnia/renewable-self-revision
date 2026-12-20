import RenewableSelfRevision.GraphAudit.Graph
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

namespace Use
structure UnitState (S : Type) where
  active : Finset S
  route : Bool
  stock : ℕ

inductive Op (S : Type)
  | credit
  | serve
  | turn
  | base
  | mend (i j : S)
  | decay (i : S)

structure Law (S : Type) where
  g : S → S → Prop
  inlet : S
  key : S
  cap : ℕ
  cost : ℕ
  paid : 0 < cost
  fits : cost < cap

variable (d : Law S)
def live (a : UnitState S) := 0 < a.stock ∧ a.active.Nonempty

def next (a : UnitState S) : Op S → UnitState S
  | .credit => {a with stock := a.stock + 1}
  | .serve => {a with stock := a.stock - 1}
  | .turn => ⟨a.active.erase d.key,!a.route,a.stock-d.cost⟩
  | .base => {a with active := insert d.inlet a.active}
  | .mend _ i => {a with active := insert i a.active}
  | .decay i => {a with active := a.active.erase i}

def prepared (a : UnitState S) := a.active = univ ∧ a.stock = d.cap
def accepts (z : Bool) (a : UnitState S) : Op S → Prop
  | .credit => z = a.route ∧ d.inlet ∈ a.active ∧ a.stock < d.cap
  | .serve => z = true ∧ a.stock > 0
  | .turn => z ≠ a.route ∧ prepared d a
  | .base => d.inlet ∉ a.active
  | .mend i j => z = a.route ∧ i ∈ a.active ∧ j ∉ a.active ∧ d.g i j
  | .decay i => i ∈ a.active

def jobs : Op S → ℕ
  | .serve => 1
  | _ => 0
def changes : Op S → ℕ
  | .turn => 1
  | _ => 0
def bill (p : Prices) : Op S → ℕ
  | .base | .mend .. => p.a
  | .credit => p.c
  | _ => 0
def discard (p : Prices) : Op S → ℕ
  | .base | .mend .. => p.a-1
  | .credit => p.c-1
  | .turn => d.cost+1
  | _ => 1
def stock (a : UnitState S) := a.active.card + 1 + a.stock

variable {d} {z : Bool} {a b : UnitState S} {j : Op S}
theorem payment (p : Prices) (h : accepts d z a j) :
    stock (next d a j) + discard d p j = stock a + bill p j ∧ 0 < discard d p j := by
  have := p.ha
  have := p.hc
  have := d.fits
  cases j with
  | serve =>
    have := h.2
    simp [next,stock,bill,discard]
    omega
  | credit => simp [next,stock,bill,discard]; omega
  | base => simp [next,stock,bill,discard,card_insert_of_notMem h]; omega
  | mend i l => simp [next,stock,bill,discard,card_insert_of_notMem h.2.2.1]; omega
  | decay i =>
    have := card_erase_add_one (a:=i) (s:=a.active) h
    simp [next,stock,bill,discard]
    omega
  | turn =>
    have hh := h.2
    have := card_erase_add_one (a:=d.key) (s:=a.active) (by rw [hh.1]; exact mem_univ _)
    have := hh.2
    simp [next,stock,bill,discard]
    omega

inductive Trace (d : Law S) (z : Bool) : UnitState S → List (Op S) → UnitState S → Prop
 | empty {a} (h : live a) : Trace d z a [] a
 | more {a b l j} (h : live a) (e : accepts d z a j)
     (t : Trace d z (next d a j) l b) : Trace d z a (j::l) b

def tally (f : Op S → ℕ) (l : List (Op S)) := (l.map f).sum

variable {l : List (Op S)}
theorem endpoint (h : Trace d z a l b) : live b := by
  induction h with
  | empty h => exact h
  | more _ _ _ ih => exact ih

theorem balance (p : Prices) (h : Trace d z a l b) :
    stock b + tally (discard d p) l = stock a + tally (bill p) l := by
  induction h with
  | empty => simp [tally]
  | more _ e _ ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    have := (payment p e).1
    omega

theorem fixed (h : Trace d z a l b) (ha : z ≠ a.route) (ht : tally changes l = 0) :
    b.route = a.route ∧ b.stock + tally jobs l = a.stock := by
  induction h with
  | empty => simp [tally]
  | @more a b l j _ e _ ih =>
    have hh : changes j + tally changes l = 0 := ht
    have hturn : j ≠ .turn := by
      intro he; subst j; simp [changes] at hh
    have he : (next d a j).route = a.route := by cases j <;> simp_all [next]
    have hu : (next d a j).stock + jobs j = a.stock := by
      cases j with
      | turn => contradiction
      | credit => exact (ha e.1).elim
      | serve =>
        have := e.2
        simp [next,jobs]; omega
      | _ => rfl
    obtain ⟨he1,he2⟩ := ih (by rwa [he]) (by omega)
    rw [he1,he]
    change _ ∧ b.stock + (jobs j + tally jobs l) = _
    exact ⟨rfl,by omega⟩

theorem locked (h : Trace d z a l b) (ha : z ≠ a.route) (ht : tally changes l = 0) :
    tally jobs l < a.stock := by
  have := (fixed h ha ht).2
  have := (endpoint h).1
  omega
end Use

end RenewableSelfRevision.GraphAudit
