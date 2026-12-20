import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace RenewableSelfRevision.Response.Ledger
open scoped Classical

structure Occupied where
  shell : ℤ
  active : ℤ
  stock : ℤ
  spare : ℤ
  app : ℤ
  pocket : ℤ
deriving DecidableEq

def blank : Occupied := ⟨0,0,0,0,0,0⟩

def packets (x : Occupied) := x.shell+x.active+x.stock+x.spare+x.app+x.pocket

inductive Act
  | none | spawn | copy | prepare | build | renew | load
  | loss | decay | lost | discard | promote
  | probe | quench | close | dispose
deriving DecidableEq

def step (x : Occupied) : Act → Occupied
  | .none => x
  | .spawn => {x with shell := 1}
  | .copy => {x with active := 1}
  | .prepare => {x with stock := 1}
  | .build => {x with spare := 1}
  | .renew => {x with app := 1,pocket := 0}
  | .load => {x with pocket := 1}
  | .loss => {x with active := 0}
  | .decay => {x with app := 0}
  | .lost | .discard => {x with spare := 0,pocket := 0}
  | .promote => {x with active := 1,spare := 0,app := 0,pocket := 0}
  | .probe | .quench | .close => {x with pocket := 0}
  | .dispose => blank

/-- Conditions on material sites. Additional work, phase and rate guards
may restrict the admitted jumps further. -/
def ready (x : Occupied) : Act → Prop
  | .none => True
  | .spawn => x = blank
  | .copy => x.shell = 1 ∧ x.active = 0
  | .prepare => x.shell = 1 ∧ x.stock = 0
  | .build => x.active = 1 ∧ x.app = 1 ∧ x.spare = 0
  | .renew => x.active = 1 ∧ x.app = 0
  | .load => x.spare = 1 ∧ x.app = 1 ∧ x.pocket = 0
  | .loss => x.active = 1
  | .decay => x.app = 1
  | .lost | .discard => x.spare = 1
  | .promote => x.active = 1 ∧ x.app = 1 ∧ x.spare = 1
  | .probe => x.pocket = 1 ∧ x.spare = 1 ∧ x.app = 1
  | .quench => x.pocket = 1
  | .close => x.app = 1
  | .dispose => x.shell = 1

def pocketOut (x : Occupied) : Act → ℤ
  | .renew | .lost | .discard | .promote | .probe | .quench | .close => x.pocket
  | _ => 0

def tick (a b : Act) : ℤ := if a=b then 1 else 0
def drop (a : Act) (z : ℤ) := if a = .dispose then z else 0

def bill (x : Occupied) (a : Act) : Occupied :=
  ⟨x.shell + tick a .spawn - drop a x.shell,
   x.active + tick a .copy - tick a .loss - drop a x.active,
   x.stock + tick a .prepare - drop a x.stock,
   x.spare + tick a .build - tick a .lost - tick a .discard -
      tick a .promote - drop a x.spare,
   x.app + tick a .renew - tick a .promote - tick a .decay - drop a x.app,
   x.pocket + tick a .load - pocketOut x a - drop a x.pocket⟩

theorem material {x : Occupied} {a : Act} (h : ready x a) : step x a = bill x a := by
  cases a <;> simp [ready] at h <;> simp [step,bill,pocketOut,tick,drop,blank] <;>
    simp_all [blank]

def imports (a : Act) :=
  tick a .spawn + tick a .copy + tick a .prepare +
    tick a .build + tick a .renew + tick a .load

def exports (x : Occupied) (a : Act) :=
  tick a .loss + tick a .lost + tick a .discard + 2*tick a .promote +
    tick a .decay + pocketOut x a + drop a (packets x)

theorem scalar {x : Occupied} {a : Act} (h : ready x a) :
    packets (step x a) = packets x + imports a - exports x a := by
  rw [material h]
  unfold imports exports packets bill drop
  split <;> simp <;> ring

def ordinary (a : Act) :=
  a ≠ .spawn ∧ a ≠ .copy ∧ a ≠ .prepare ∧ a ≠ .dispose

theorem target {x : Occupied} {a : Act} (h : ordinary a) :
    imports a = tick a .build + tick a .renew + tick a .load ∧
    exports x a = tick a .loss + tick a .lost + tick a .discard +
      2*tick a .promote + tick a .decay + pocketOut x a := by
  simp [imports,exports,tick,drop,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem decay_then_rebuild {x : Occupied}
    (hc : x.active = 1) (ha : x.app = 1) (hl : x.pocket = 1) :
    let y := step x .decay
    ready x .decay ∧ y.pocket = 1 ∧ ready y .renew ∧
    pocketOut y .renew = 1 ∧ (step y .renew).pocket = 0 ∧
    packets (step y .renew) = packets x - 1 := by
  simp [ready,step,ha,hc,hl,pocketOut,packets]

theorem loaded_disposal (x : Occupied) :
    exports x .dispose = packets x ∧ pocketOut x .dispose = 0 ∧
      step x .dispose = blank := by simp [step,pocketOut,exports,tick,drop]

end RenewableSelfRevision.Response.Ledger


