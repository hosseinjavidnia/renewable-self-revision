import RenewableSelfRevision.Exchange.Assembly
import RenewableSelfRevision.Admission.Ports

noncomputable section
namespace RenewableSelfRevision.Exchange.Ledger
open Finset
open RenewableSelfRevision.Admission
open scoped Classical

def signal (K : ℕ) (x : Cell) (i : Option (Fin 3)) : ℝ :=
  if ready x then match i with
    | none => 1
    | some 0 => (stock x+1:ℝ)/(capacity K+2:ℝ)
    | some 1 => (2-(if x.damaged true then 1 else 0):ℝ)/2
    | some _ => (2-(if x.damaged false then 1 else 0):ℝ)/2
  else -1

def snapshot (K : ℕ) (e : Bool) (j : Fin 3) : State :=
  endState (due K) empty (setup K e ++ assay e (some j))

theorem states {K : ℕ} (hK : 17 ≤ K) (e : Bool) (j : Fin 3) :
    snapshot K e j (some true) = execute (due K) (loadedCell K e 1) (probe j) ∧
    snapshot K e j (some false) = loadedCell K e 1 := by
  rw [snapshot,end_append,(setup_spec hK e).2]
  exact ⟨rfl,rfl⟩

theorem response_paid {K : ℕ} (hK : 17 ≤ K) (e : Bool) (p : Wiring)
    (j : Fin 3) (z : Fin 4) :
    let x := snapshot K e j
    readPort p (signal K (x (some true))) z -
      readPort p (signal K (x (some false))) z = response p (capacity K) j z := by
  intro x
  let y := loadedCell K e 1
  let v := signal K y
  let w := (stock y:ℝ)
  have he : v (some j) = if j=0 then (w+1)/(capacity K+2) else (2-0)/2 := by
    fin_cases j <;> norm_num [v,signal,ready,y,loadedCell,stockPair,active,blank,w]
  have ht : signal K (execute (due K) y (probe j)) =
      Function.update v (some j) (if j=0 then (w+1+1)/(capacity K+2) else (2-1)/2) := by
    funext i
    cases i with
    | none =>
      rw [Function.update_of_ne (show none ≠ some j by simp)]
      fin_cases j <;> norm_num [signal,ready,v,y,loadedCell,stockPair,active,blank,probe,execute]
    | some i =>
      fin_cases i <;> fin_cases j <;>
        norm_num [Function.update,signal,ready,v,y,loadedCell,stockPair,active,blank,probe,execute,
          stock,w,add_assoc]
  unfold x
  rw [(states hK e j).1,(states hK e j).2,ht]
  exact signatures p _ _ _ _ he z

def observed (K : ℕ) (e : Bool) (p : Wiring) (j : Fin 3) (z : Fin 4) : ℝ :=
  let x := snapshot K e j
  readPort p (signal K (x (some true))) z -
    readPort p (signal K (x (some false))) z

theorem identify_exact {K : ℕ} (hK : 17 ≤ K) (e : Bool) (p : Wiring) :
    (∀ j z, z ≠ p (some j) → |observed K e p j z| < |observed K e p j (p (some j))|) ∧
    (∀ z, (∀ j, z ≠ p (some j)) ↔ z = p none) := by
  apply exact_recovery p (capacity K) (fun _ => 0)
  · intro j
    simp only [perturbation]
    split <;> norm_num
    positivity
  intro j z
  have he : observed K e p j z = _ := response_paid hK e p j z
  simp [he]

def resolved (K : ℕ) (e : Bool) := endState (due K) empty (setup K e ++ assay e none)

theorem diagnosis {K : ℕ} (hK : 17 ≤ K) (e a : Bool) :
    let x := resolved K e (some a)
    x.failed = true ↔ a ≠ e := by
  rw [resolved,end_append,(setup_spec hK e).2]
  cases e <;> cases a <;> simp [assay,endState,tests,shift,execute,tested,loadedCell,stockPair,
    active,blank,slot]

theorem unpaid (K : ℕ) :
    let n := loadedCell K true 1
    let t := loadedCell K false 1
    ¬ allowed (due K) (execute (due K) n (.maint true)) (.maint false) ∧
    allowed (due K) t .move ∧ ¬ allowed (due K) (execute (due K) t .move) (.maint true) := by
  simp [loadedCell,stockPair,execute,allowed,ready,active,blank,H₀,L₀,high,low,due,reserve]

end RenewableSelfRevision.Exchange.Ledger

