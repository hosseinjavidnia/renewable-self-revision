import RenewableSelfRevision.GraphAudit.Graph
import RenewableSelfRevision.TrialAudit.Drop
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open Finset
structure Net (S : Type) where
  arcs : S → S → Prop
  shell : S → Prop
  mount : S → Bool → Prop
  intake : S → Prop
  switch : S → Bool → Prop
  allow : Bool → Bool → Prop
  start : S
  capacity : ℕ
  cost : ℕ
  enabled : Prop
  raw : Prop
  shellLoss : Prop

structure State (S : Type) where
  unused : Bool
  live : Finset S
  latch : Bool
  route : Option Bool
  energy : ℕ
  phase : Bool

namespace Net
variable {S : Type} [Fintype S] (g : Net S)

inductive Op (S : Type)
  | openStart
  | wash
  | grow (i j : S)
  | remove (i : S)
  | close (i : S)
  | damage
  | add (i : S) (z : Bool)
  | unseat
  | charge (i : S)
  | invert (i : S)
  | flip

def startAt (S : Type) (z : Bool) : State S := ⟨true,∅,false,none,0,z⟩
def bring (S : Type) (a : Finset S) (z : Bool) : State S := ⟨false,a,true,none,0,z⟩
def steady (z : Bool) (x : ℕ) : State S := ⟨false,univ,true,some z,x,z⟩
def armed (z : Bool) : State S := steady z g.capacity

def fires (s : State S) : Op S → Prop
  | .openStart => s.unused ∧ g.start ∉ s.live ∧ g.enabled
  | .wash => s.unused
  | .grow i j => s.latch ∧ i ∈ s.live ∧ j ∉ s.live ∧ g.arcs i j
  | .remove i => i ∈ s.live
  | .close i => ¬s.latch ∧ i ∈ s.live ∧ g.shell i
  | .damage => s.latch ∧ g.shellLoss
  | .add i z => s.route = none ∧ i ∈ s.live ∧ g.mount i z
  | .unseat => s.route ≠ none ∧ g.raw
  | .charge i => s.latch ∧ i ∈ s.live ∧ g.intake i ∧ s.energy < g.capacity ∧
                  ∃ z, s.route = some z ∧ g.allow z s.phase
  | .invert i => i ∈ s.live ∧ g.cost ≤ s.energy ∧ ∃ z, s.route = some z ∧ g.switch i z
  | .flip => True

def move (s : State S) : Op S → State S
  | .openStart => {s with unused := false,live := insert g.start s.live}
  | .wash => {s with unused := false}
  | .grow _ j => {s with live := insert j s.live}
  | .remove i => {s with live := s.live.erase i}
  | .close _ => {s with latch := true}
  | .damage => {s with latch := false}
  | .add _ z => {s with route := some z}
  | .unseat => {s with route := none}
  | .charge _ => {s with energy := s.energy+1}
  | .invert i => {s with energy := s.energy-g.cost,live := s.live.erase i, route := s.route.map Bool.not}
  | .flip => {s with phase := !s.phase}

def input : Op S → ℕ
  | .openStart | .grow .. | .close .. | .add .. | .charge .. => 1
  | _ => 0
def loss : Op S → ℕ
  | .remove .. | .damage | .unseat => 1
  | .invert .. => g.cost + 1
  | _ => 0
def stock (s : State S) := s.energy + s.live.card + s.latch.toNat + s.route.isSome.toNat

omit [Fintype S] in
theorem balance (s : State S) (i : Op S) (h : g.fires s i) :
    stock (g.move s i) + g.loss i = stock s + input i := by
  rcases s with ⟨u,l,a,b,e,z⟩
  cases i <;> simp only [fires] at h <;> simp only [stock,move,loss,input]
  · rw [card_insert_of_notMem h.2.1]; omega
  · rw [card_insert_of_notMem h.2.2.1]; omega
  · have := card_pos.mpr ⟨_,h⟩
    rw [card_erase_of_mem h]; omega
  · simp [Bool.eq_false_iff.mpr h.1]; omega
  · simp [h.1]; omega
  · simp [h.1]
  · cases b <;> simp_all
  · omega
  · obtain ⟨hi,hc,t,hb,_⟩ := h
    have := card_pos.mpr ⟨_,hi⟩
    rw [card_erase_of_mem hi,hb]; simp; omega

omit [Fintype S] in
theorem empty (s : State S) (i : Op S) (hu : s.unused = false) (he : s.live = ∅)
    (h : g.fires s i) :
    (g.move s i).unused = false ∧ (g.move s i).live = ∅ := by
  cases i <;> simp_all [fires,move]
end Net

end RenewableSelfRevision.TrialAudit
