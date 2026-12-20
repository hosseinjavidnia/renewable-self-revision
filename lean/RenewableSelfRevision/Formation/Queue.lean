import RenewableSelfRevision.Formation.Primary

open Finset Filter Real Topology RenewableSelfRevision.Entry
noncomputable section
namespace RenewableSelfRevision.Formation.Queue

/-- One step records actual deployment, receipt and correct restored
change. The queue contains the unspent units tagged by this last event. -/
structure Turn where
  deploy : Bool
  receipt : Bool
  change : Bool
  real : change → deploy

def spent (a : Turn) (q : List Bool) := if a.deploy then q.take 1 else []
def waiting (a : Turn) (q : List Bool) := if a.deploy then q.drop 1 else q

def next (B : ℕ) (a : Turn) (q : List Bool) :=
  if a.receipt && decide ((waiting a q).length < B)
  then waiting a q ++ [a.change] else waiting a q

def credited (a : Turn) := if a.change && a.receipt then 1 else 0
def count (q : List Bool) := q.count true

theorem conserve (B : ℕ) (a : Turn) (q : List Bool) (hc : q.length ≤ B)
    (hp : a.deploy → 0 < q.length) :
    (next B a q).length ≤ B ∧
    count (spent a q) + count (next B a q) = count q + credited a := by
  rcases a with ⟨d,r,c,h⟩
  cases d <;> cases r <;> cases c <;> cases q <;>
    simp [count,spent,waiting,next,credited] at * <;>
    (try split_ifs) <;> (try simp [List.count_cons]) <;> first | omega | exact Bool.false_ne_true (h rfl)

inductive Protocol (B : ℕ) : List Bool → List Turn → List Bool → List Bool → Prop
  | endRun (q) (hc : q.length ≤ B) : Protocol B q [] q []
  | proceed {q a w q' out} (hc : q.length ≤ B) (hp : a.deploy → 0 < q.length)
      (rest : Protocol B (next B a q) w q' out) :
      Protocol B q (a::w) q' (spent a q ++ out)

theorem exact_remainder {B : ℕ} {q w q' out} (h : Protocol B q w q' out) :
    count out + count q' = count q + (w.map credited).sum ∧ count q' ≤ B := by
  induction h with
  | endRun q hc =>
    exact ⟨by simp [count],List.count_le_length.trans hc⟩
  | @proceed q a w q' out hc hp h ih =>
    have he := (conserve B a q hc hp).2
    have hu : count (spent a q ++ out) = count (spent a q) + count out := List.count_append
    rw [hu,List.map_cons,List.sum_cons]
    exact ⟨by omega,ih.2⟩

/-- With one initial unmarked primer the number credited to actual
subsequent use is within capacity of the arrival count. -/
theorem used {B : ℕ} {w q' out} (h : Protocol B [false] w q' out) :
    count out ≤ (w.map credited).sum ∧ (w.map credited).sum ≤ count out + B := by
  obtain ⟨he,hb⟩ := exact_remainder h
  rw [show count [false] = 0 by simp [count]] at he
  omega

end RenewableSelfRevision.Formation.Queue
