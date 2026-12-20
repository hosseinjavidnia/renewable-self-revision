import RenewableSelfRevision.Exchange.Ledger
import RenewableSelfRevision.Exchange.Budget

namespace RenewableSelfRevision.Exchange.Ledger

instance readyDec (x : Cell) : Decidable (ready x) := by unfold ready; infer_instance
instance capDec (W L : ℕ) (x : Cell) : Decidable (cap W L x) := by unfold cap; infer_instance
instance ordinaryDec (a : Op) : Decidable (ordinary a) := by
  cases a <;> unfold ordinary <;> infer_instance
instance idleDec (a : Op) : Decidable (a = .idle) := by
  cases a <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
instance allowedDec (r : ℕ) (x : Cell) (a : Op) : Decidable (allowed r x a) := by
  cases a <;> unfold allowed <;> infer_instance
instance checkDec (r : ℕ) (x : State) (a : Input) : Decidable (check r x a) := by
  unfold check; infer_instance
instance readyCapDec (W L : ℕ) (x : State) : Decidable (readyCap W L x) := by
  unfold readyCap; infer_instance
instance feasibleDec (r W L : ℕ) (x : State) : (l : List Input) → Decidable (feasible r W L x l)
  | [] => by unfold feasible; infer_instance
  | a::as => by
    unfold feasible
    letI := feasibleDec r W L (advance r x a) as
    infer_instance

def slot {α : Type*} (f t n : α) : Slot → α
  | none => f
  | some true => t
  | some false => n

def empty := slot active blank blank
def hostOnly (a : Op) := slot a .idle .idle
def tests (a b : Op) := slot .idle a b
def buildOne (i : Bool) (j : Fin 6) : Input :=
  if i then tests (.fill j 1) .idle else tests .idle (.fill j 1)
def assembly : List Input :=
  [0,1,2,3,4,5].map (buildOne true) ++ [0,1,2,3,4,5].map (buildOne false)

def load (K : ℕ) (e : Bool) : Op :=
  .feed (high (due K) (reserve K) e) (low (due K) e)

def setup (K : ℕ) (e : Bool) : List Input :=
  [hostOnly (load K e)] ++ assembly ++
    [tests (load K e) (load K e),tests (.fee 1) (.fee 1)]

def probe : Fin 3 → Op
  | 0 => .probe
  | 1 => .impact true
  | _ => .impact false

/-- Both forced races complete. The unviable arm fails precisely at
the first unpaid maintenance bill. -/
def assay (e : Bool) : Option (Fin 3) → List Input
  | some j => [tests (probe j) .idle]
  | none => [tests .move .idle,
    tests (if e then .maint true else .failure) (.maint true),
    tests (if e then .maint false else .idle) (if e then .failure else .maint false)]

def teardown : List Input := [tests (.clear 1) .idle,tests .idle (.clear 1)]
def finish (e : Bool) : List Input :=
  [hostOnly (.fee 1),hostOnly (if e then .move else .idle),
   hostOnly (.maint true),hostOnly (.maint false),hostOnly .expire]
def script (K : ℕ) (e : Bool) (j : Option (Fin 3)) :=
  setup K e ++ assay e j ++ teardown ++ finish e

theorem assembly_payment : (assembly.map build).sum = 12 ∧ (assembly.map ctrl).sum = 0 := by
  decide

theorem paid (K : ℕ) (e : Bool) (j : Option (Fin 3)) :
    let l := script K e j
    (l.map build).sum = 12 ∧ (l.map ctrl).sum = 5 := by
  intro l
  unfold l script setup
  simp only [List.map_append,List.sum_append,assembly_payment]
  cases j with
  | none => cases e <;> simp [assay,finish,teardown,hostOnly,tests,slot,build,clear,ctrl,prep,
    disposal,control,Fintype.sum_option,load]
  | some j =>
    have hp : prep (probe j) = 0 ∧ disposal (probe j) = 0 ∧ control (probe j) = 0 :=
      by fin_cases j <;> decide
    cases e <;> simp [assay,finish,teardown,hostOnly,tests,slot,build,clear,ctrl,
      prep,disposal,control,Fintype.sum_option,load] <;> exact hp


end RenewableSelfRevision.Exchange.Ledger
