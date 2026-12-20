import RenewableSelfRevision.WitnessAudit.Operations

noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
structure Rates where
  start : ℝ
  gain : ℝ
  loss : ℝ
  install : ℝ
  credit : ℝ
  exit : ℝ
  hs : 0 ≤ start
  hg : 0 < gain
  hl : 0 ≤ loss
  hi : 0 < install
  hc : 0 < credit
  he : 0 < exit

structure State (S : Type) where
  active : Finset S
  installed : Bool
  stock : ℕ

inductive Tag (S : Type)
  | activate
  | gain (x y : S)
  | lose (i : S)
  | install
  | credit

variable {S : Type} [Fintype S] (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ)
def on (a : State S) : Finset (S × S) :=
  (a.active ×ˢ a.activeᶜ).filter (fun p => R p.1 p.2)
def weight : Tag S → ℝ
  | .activate => k.start
  | .gain .. => k.gain
  | .lose .. => k.loss
  | .install => k.install
  | .credit => k.credit
def move (a : State S) : Tag S → State S
  | .activate => {a with active := insert s a.active}
  | .gain _ y => {a with active := insert y a.active}
  | .lose i => {a with active := a.active.erase i}
  | .install => {a with installed := true}
  | .credit => {a with stock := a.stock + 1}

def seed (a : State S) := if s ∈ a.active then ∅ else ({Tag.activate} : Finset (Tag S))
def fitted (a : State S) :=
  if r ∈ a.active ∧ a.installed = false then ({Tag.install} : Finset (Tag S)) else ∅
def inflow (a : State S) :=
  if s ∈ a.active ∧ a.installed = true ∧ a.stock < E then ({Tag.credit} : Finset (Tag S)) else ∅
def gains (a : State S) := (on R a).image (fun p => Tag.gain p.1 p.2)
def losses (a : State S) := a.active.image Tag.lose
def enabled (a : State S) :=
  seed s a ∪ fitted r a ∪ inflow s E a ∪ gains R a ∪ losses a
def total (a : State S) := k.exit + ∑ j ∈ enabled R s r E a, weight k j
def cap (m : ℕ) :=
  k.start + (m*(m-1):ℕ)*k.gain + m*k.loss + k.install + k.credit + k.exit

omit [Fintype S] in
theorem nonnegative (j : Tag S) : 0 ≤ weight k j := by
  cases j
  · exact k.hs
  · exact k.hg.le
  · exact k.hl
  · exact k.hi.le
  · exact k.hc.le

theorem positive (a : State S) : 0 < total R s r k E a :=
  add_pos_of_pos_of_nonneg k.he (sum_nonneg fun _ _ => nonnegative k _)

theorem mem (a : State S) (j : Tag S) : j ∈ enabled R s r E a ↔
    match j with
    | .activate => s ∉ a.active
    | .install => r ∈ a.active ∧ a.installed = false
    | .credit => s ∈ a.active ∧ a.installed = true ∧ a.stock < E
    | .gain i l => i ∈ a.active ∧ l ∉ a.active ∧ R i l
    | .lose i => i ∈ a.active := by
  have hi {p : Prop} [Decidable p] {x y : Tag S} :
      x ∈ (if p then {y} else (∅ : Finset _)) ↔ p ∧ x = y := by split <;> simp_all
  have hn {p : Prop} [Decidable p] {x y : Tag S} :
      x ∈ (if p then ∅ else ({y} : Finset _)) ↔ ¬p ∧ x = y := by split <;> simp_all
  cases j <;> simp [enabled,seed,fitted,inflow,gains,losses,on,hi,hn, and_assoc]
end RenewableSelfRevision.GraphAudit
