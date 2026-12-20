import RenewableSelfRevision.Commit.Line
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

open RenewableSelfRevision.Chamber
namespace Line


def startCell (c : Bool) : Z := ⟨some c,none,true,false,2000,fun _ => 1,0,0⟩
def charge (c : Bool) (k : ℕ) : I := (c,.instruction .learn 0 k)
def supply (c : Bool) (k : ℕ) : List I := List.replicate k (c,.reaction .input)
def beginning (c : Bool) : List I :=
  [(c,.reaction (.copy (!c))),(c,.reaction (.load (!c)))] ++ supply c 2
def assay (c : Bool) : List I :=
  [(c,.instruction .control 1 0),(c,.reaction (.probe (!c) true))]
def eval (c : Bool) : List I := [charge c 1,charge c 1,charge c 1,(c,.reaction .readout)]
def accepted (c : Bool) := beginning c ++ assay c ++ eval c ++ supply c 10

def deploy (c : Bool) : List I :=
  [charge c 31,(c,.reaction (.promote (!c))),(!c,.reaction (.repair none)),
    (!c,.reaction (.repair (some false))),(!c,.reaction (.repair (some true)))]
def erase (c : Bool) : List I :=
  [charge c 7,(c,.reaction .rebuild),(c,.reaction .readout)] ++ supply c 48
def newDemand (c : Bool) : List I :=
  [(c,.reaction (.harm none)),(c,.reaction (.harm (some false))),
   (c,.reaction (.harm (some true)))]
def turn (c : Bool) := accepted c ++ deploy c ++ erase (!c) ++ newDemand (!c)
def settled (c : Bool) : Z := ⟨some c,none,true,false,2000,fun _ => 0,0,0⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem loaded (c : Bool) :
    affordable (startCell c) (beginning c) ∧
    (finish (startCell c) (beginning c)).work = 2000 ∧
    (finish (startCell c) (beginning c)).pocket = true := by
  cases c <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem measured (c : Bool) :
    affordable (startCell c) (accepted c) ∧
    (finish (startCell c) (accepted c)).work = 2000 ∧
    (finish (startCell c) (accepted c)).pocket = false ∧
    (finish (startCell c) (accepted c)).trial (!c) true = 1 := by
  cases c <;> decide

end Line
end RenewableSelfRevision.Commit
