import RenewableSelfRevision.Commit.Program
import RenewableSelfRevision.Chamber.Accounting
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

open RenewableSelfRevision.Chamber
namespace Line


def same (x y : Z) := x.active = y.active ∧ x.spare = y.spare ∧ x.kit = y.kit ∧
  x.pocket = y.pocket ∧ x.work = y.work ∧ (∀ j, x.damage j = y.damage j) ∧
    (∀ i b, x.trial i b = y.trial i b) ∧ x.occupied = y.occupied

instance (x y : Z) : Decidable (same x y) := by unfold same;infer_instance
theorem agree {x y : Z} (h : same x y) : x = y := by
  cases x;cases y
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact State.mk.injEq .. |>.mpr ⟨h0,h1,h2,h3,h4,funext h5,funext fun i => funext (h6 i),h7⟩

def ready (c : Bool) := accepted c ++ deploy c ++ erase (!c)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem deployed (c : Bool) :
    affordable (startCell c) (accepted c ++ deploy c) ∧
    (finish (startCell c) (accepted c ++ deploy c)).work = 1964 ∧
    (finish (startCell c) (accepted c ++ deploy c)).kit = false ∧
    (finish (startCell c) (accepted c ++ deploy c)).active = some (!c) := by
  cases c <;> decide

theorem renewed (c : Bool) :
    affordable (startCell c) (ready c) ∧
    same (finish (startCell c) (ready c)) (settled (!c)) := by
  cases c <;> decide

theorem paid (c : Bool) :
    Steps (cap 0) feeTable (startCell c) (expand (startCell c) (ready c)) (settled (!c)) := by
  rw [← agree (renewed c).2]
  exact legal (renewed c).1

def split (g : Kind) (r : S) := match r.e with
  | .reaction _ => 0
  | .instruction k _ o => match g,k with
    | .learn,.learn | .control,.control => feeTable.debit o
    | _,_ => 0

theorem pieces (g : Kind) : billed feeTable g = split g := by
  funext r
  rcases r with ⟨_,_,_|⟨_|_,_,_⟩⟩ <;> cases g <;> simp [split,billed]

theorem debits (c : Bool) :
    let w := expand (startCell c) (ready c)
    tally takes w = 60 ∧ tally (physical feeTable) w = 13 ∧
    tally (billed feeTable .learn) w = 46 ∧ tally (billed feeTable .control) w = 1 := by
  dsimp only
  rw [pieces,pieces]
  cases c <;> decide

theorem impact (c : Bool) :
    Steps (cap 0) feeTable (settled c) (expand (settled c) (newDemand c)) (startCell c) := by
  have hh : affordable (settled c) (newDemand c) ∧
      same (finish (settled c) (newDemand c)) (startCell c) := by
    cases c <;> decide
  rw [← agree hh.2]
  exact legal hh.1

theorem repeated (c : Bool) :
    let v := expand (startCell c) (ready c)
    let w := expand (settled (!c)) (newDemand (!c))
    let u := expand (startCell (!c)) (ready (!c))
    Steps (cap 0) feeTable (startCell c) ((v ++ w) ++ u) (settled c) := by
  simpa only [Bool.not_not] using (((paid c).append (impact (!c))).append (paid (!c)))

end Line
end RenewableSelfRevision.Commit
