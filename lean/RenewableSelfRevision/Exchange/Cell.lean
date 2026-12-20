import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

namespace RenewableSelfRevision.Exchange.Ledger
open Finset

abbrev Slot := Option Bool

/-- Two shells at 0,1. Two constructors at 2,3. Damage packets at 4,5. -/
structure Cell where
  z : Finset (Fin 6)
  H : ℕ
  L : ℕ
  damaged : Bool → Bool
  failed : Bool

def blank : Cell := ⟨∅,0,0,fun _ => false,false⟩
def active : Cell := {blank with z := univ}

def ready (x : Cell) := x.z = univ ∧ x.failed = false

def cap (W localCap : ℕ) (x : Cell) :=
  x.H + x.L ≤ W ∧ x.H ≤ localCap ∧ x.L ≤ localCap

inductive Op
  | idle
  | feed (a b : ℕ)
  | probe
  | impact (i : Bool)
  | fill (site : Fin 6) (price : ℕ)
  | clear (price : ℕ)
  | fee (price : ℕ)
  | move
  | maint (high : Bool)
  | loss (high : Bool)
  | failure
  | expire

def constructorSite (i : Bool) : Fin 6 := if i then 2 else 3

def allowed (r : ℕ) (x : Cell) : Op → Prop
  | .idle => True
  | .feed _ _ => ready x ∧ x.H = 0 ∧ x.L = 0
  | .probe => ready x
  | .impact i => ready x ∧ x.damaged i = false
  | .fill j b => x.failed = false ∧ j ∉ x.z ∧ 0 < b
  | .clear b => 0 < b
  | .fee b => ready x ∧ b ≤ x.H ∧ 0 < b
  | .move => ready x ∧ 2*r ≤ x.H
  | .maint i => ready x ∧ r ≤ (if i then x.H else x.L)
  | .loss i => constructorSite i ∈ x.z ∧ x.failed = false
  | .failure => x.failed = false
  | .expire => True

def execute (r : ℕ) (x : Cell) : Op → Cell
  | .idle => x
  | .feed a b => {x with H := x.H+a, L := x.L+b}
  | .probe => {x with L := x.L+1}
  | .impact i => {x with damaged := fun k => if k = i then true else x.damaged k}
  | .fill j _ => {x with z := insert j x.z}
  | .clear _ => blank
  | .fee b => {x with H := x.H-b}
  | .move => {x with H := x.H-2*r, L := x.L+r}
  | .maint i => if i then {x with H := x.H-r} else {x with L := x.L-r}
  | .loss i => {x with z := x.z.erase (constructorSite i), failed := true}
  | .failure => {x with failed := true}
  | .expire => {x with H := 0, L := 0}

def prep : Op → ℕ
  | .fill _ b => b
  | _ => 0
def disposal : Op → ℕ
  | .clear b => b
  | _ => 0
def control : Op → ℕ
  | .fee b => b
  | _ => 0
def imports : Op → ℕ
  | .feed a b => a+b
  | .probe => 1
  | _ => 0
def exports (x : Cell) : Op → ℕ
  | .clear _ | .expire => x.H+x.L
  | _ => 0
def units : Op → ℕ
  | .move | .maint _ => 1
  | _ => 0
def transfer : Op → ℕ
  | .move => 1
  | _ => 0
def maintenance (i : Bool) : Op → ℕ
  | .maint j => if i=j then 1 else 0
  | _ => 0
def materialIn : Op → ℕ
  | .fill _ _ => 1
  | _ => 0
def channel (i : Fin 6) : Op → ℕ
  | .fill j _ => if i=j then 1 else 0
  | _ => 0
def materialOut (x : Cell) : Op → ℕ
  | .clear _ => x.z.card
  | .loss _ => 1
  | _ => 0

def stock (x : Cell) := x.H+x.L

theorem work {r : ℕ} {x : Cell} {a : Op} (h : allowed r x a) :
    stock (execute r x a) + exports x a + control a + r*units a =
      stock x + imports a := by
  cases a <;> simp [execute,stock,exports,control,imports,units,blank,allowed] at *
  all_goals first | omega | split_ifs at * <;> simp_all <;> omega

theorem material {r : ℕ} {x : Cell} {a : Op} (h : allowed r x a) :
    (execute r x a).z.card + materialOut x a = x.z.card + materialIn a := by
  cases a <;> simp [execute,materialOut,materialIn,blank,allowed] at *
  · exact card_insert_of_notMem h.2.1
  · split <;> simp
  · exact card_erase_add_one h.1

theorem debits (a : Op) :
    units a = transfer a + maintenance true a + maintenance false a := by
  cases a <;> simp [units,transfer,maintenance]
  split <;> simp_all

theorem feeds (a : Op) : materialIn a = ∑ j : Fin 6, channel j a := by
  cases a <;> simp [materialIn,channel]

theorem unaffordable (r : ℕ) (x : Cell) (h : x.failed = false) :
    allowed r x .failure ∧ stock (execute r x .failure) = stock x ∧
    units .failure = 0 ∧ (execute r x .failure).failed = true := ⟨h,rfl,rfl,rfl⟩

theorem blocked (r : ℕ) (x : Cell) (h : x.failed = true) (a : Op) (ha : allowed r x a) :
    a = .idle ∨ a = .expire ∨ ∃ b, 0 < b ∧ a = .clear b := by
  cases a <;> simp [allowed,ready,h] at *
  exact ha

end RenewableSelfRevision.Exchange.Ledger

