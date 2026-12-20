import RenewableSelfRevision.Hardware.Catalogue
import RenewableSelfRevision.Formation.Schedule

open Real Set RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Hardware.Droplet

/-- States are along a prescribed positive route. Any other next jump
leaves this constructive subevent, even if the droplet stays alive. -/
inductive State
  | bare | twin | ready | loaded | marked | changed | cleared
  deriving DecidableEq, Fintype

abbrev Cell := Bool × State

-- The leading bit is the occupant of the retained site. A second
-- copy remains free until disposal following the handoff.
def advance : Cell → Cell
  | (x,.bare) => (x,.twin)
  | (x,.twin) => (x,.ready)
  | (x,.ready) => (x,.loaded)
  | (x,.loaded) => (x,.marked)
  | (x,.marked) => (!x,.changed)
  | (x,.changed) => (x,.cleared)
  | (x,.cleared) => (x,.bare)

def count : State → ℕ
  | .bare | .cleared => 1
  | .twin | .changed => 2
  | .ready => 3
  | .loaded => 4
  | .marked => 5

def feed : State → ℕ
  | .bare | .twin | .ready => 1
  | _ => 0

def substrate : State → ℕ
  | .loaded | .cleared => 1
  | _ => 0

def dumps : State → ℕ
  | .marked => 3
  | .changed | .cleared => 1
  | _ => 0

/-- One fuel substrate for each productive ligand or service reaction.
F exports the original occupant, the spent ligand and the pocket.
The spare free parent then leaves on its own disposal transition. -/
theorem mass : ∀ c : Cell, count (advance c).2 + dumps c.2 =
    count c.2 + feed c.2 + substrate c.2 := by decide

def chain (c : Cell) (n : ℕ) := advance^[n] c

theorem path (x : Bool) :
    chain (x,.bare) 2 = (x,.ready) ∧ chain (x,.bare) 3 = (x,.loaded) ∧
    chain (x,.bare) 4 = (x,.marked) ∧ chain (x,.bare) 5 = (!x,.changed) ∧
    chain (x,.bare) 6 = (!x,.cleared) ∧ chain (x,.bare) 7 = (!x,.bare) ∧
    chain (x,.bare) 9 = (!x,.ready) ∧ chain (x,.ready) 7 = (!x,.ready) ∧
    chain (x,.ready) 14 = (x,.ready) := by cases x <;> decide

theorem stock (c : Cell) (n : ℕ) :
    count (chain c n).2 + ∑ i ∈ Finset.range n, dumps (chain c i).2 =
    count c.2 + ∑ i ∈ Finset.range n, (feed (chain c i).2 + substrate (chain c i).2) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,
      show chain c (n+1) = advance (chain c n) from Function.iterate_succ_apply' ..]
    have hh := mass (chain c n)
    omega

theorem funded {W C n : ℕ} (debit : ℕ → ℕ) (h : ∀ i < n, debit i ≤ C)
    (hw : n*C ≤ W) (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ Finset.range j, debit i ≤ W := by
  calc
    _ ≤ ∑ _i ∈ Finset.range j, C := Finset.sum_le_sum
      (fun i hi => h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj))
    _ = j*C := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ hj).trans hw

open Compatibility MeasureTheory ProbabilityTheory

variable {V E Ω : Type*} (G : Compatibility V E) (i : E) [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Marks (Key V E) μ)

def label (x : Bool) := if x then G.r i else G.l i

def need : Cell → Option (Key V E)
  | (x,.bare) => some (vertex (label G i x) false)
  | (x,.twin) => some (vertex (label G i x) true)
  | (x,.ready) => some (edge i x false)
  | (x,.marked) => some (edge i x true)
  | _ => none

theorem available {ω : Ω} (h : ω ∈ G.motif M i) (c : Cell) (k : Key V E)
    (hreq : need G i c = some k) : ω ∈ M.hit k := by
  refine mem_iInter₂.mp h.2 k ?_
  rcases c with ⟨x,a⟩
  cases a <;> cases x <;> simp [need,label] at hreq <;> subst k <;> simp [channels]

/-- Matched local profile on both sides. A switch on a later
assay is a new requirement on the external law. -/
theorem orientation {ω : Ω} (h : ω ∈ G.motif M i) :
    ∃ x : Bool, ω ∉ M.hit (bit (label G i x)) ∧ ω ∈ M.hit (bit (label G i (!x))) := by
  rcases h.1 with h|h
  · exact ⟨true,h.2,h.1⟩
  exact ⟨false,h.1,h.2⟩

end RenewableSelfRevision.Hardware.Droplet

