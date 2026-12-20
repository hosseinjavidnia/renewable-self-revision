import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic.Linarith

/-! S12.19. Executable propagation over one registered event record.
A state is an entire profile and one particular reachable colour set.
The transfer maps include interval certificates and role projection. -/
namespace RenewableSelfRevision.HistoricalCore.Rooted

abbrev Node (V R : Type*) := V × Finset R

structure Record (V R E : Type*) where
  root : Node V R
  offered : ℕ → V → Finset E
  target : ℕ → V → E → V
  transfer : ℕ → Node V R → E → Finset R

namespace Record
open Finset
variable {V R E : Type*} (D : Record V R E)

def out (n : ℕ) (x : Node V R) (a : E) : Node V R :=
  (D.target n x.1 a, D.transfer n x a)

def relay (n : ℕ) (x y : Node V R) :=
  ∃ a ∈ D.offered n x.1, (D.transfer n x a).Nonempty ∧ D.out n x a = y

inductive Chain : ℕ → Node V R → Prop
  | start : Chain 0 D.root
  | next {n x y} : Chain n x → D.relay n x y → Chain (n+1) y

section Recurrence
variable [DecidableEq V] [DecidableEq R]

def next (n : ℕ) (x : Node V R) : Finset (Node V R) :=
  ((D.offered n x.1).filter (fun a => (D.transfer n x a).Nonempty)).image (D.out n x)

def bag : ℕ → Finset (Node V R)
  | 0 => {D.root}
  | n+1 => (bag n).biUnion (D.next n)

theorem exact_relay (n : ℕ) (x y : Node V R) : y ∈ D.next n x ↔ D.relay n x y := by
  simp only [next,mem_image,mem_filter,relay]
  exact ⟨fun ⟨a,⟨h,h'⟩,e⟩ => ⟨a,h,h',e⟩,fun ⟨a,h,h',e⟩ => ⟨a,⟨h,h'⟩,e⟩⟩

theorem exact_bag (n : ℕ) (x : Node V R) : x ∈ D.bag n ↔ D.Chain n x := by
  induction n generalizing x with
  | zero =>
    rw [bag,mem_singleton]
    constructor
    · rintro rfl; exact .start
    · intro h; cases h; rfl
  | succ n ih =>
    rw [bag,mem_biUnion]
    constructor
    · rintro ⟨x,hx,he⟩
      exact .next ((ih _).mp hx) ((D.exact_relay _ _ _).mp he)
    · intro h
      cases h with
      | next h r => exact ⟨_,(ih _).mpr h,(D.exact_relay _ _ _).mpr r⟩

def reports (n : ℕ) := (D.bag n).image Prod.fst

theorem decision (n : ℕ) (v : V) :
    v ∈ D.reports n ↔ ∃ C, D.Chain n (v,C) := by
  rw [reports,mem_image]
  constructor
  · rintro ⟨⟨u,C⟩,h,rfl⟩
    exact ⟨C,(D.exact_bag _ _).mp h⟩
  rintro ⟨C,h⟩
  exact ⟨_,(D.exact_bag _ _).mpr h,rfl⟩

end Recurrence

/-- Terminal-specific cuts. A necessary route predicate can exclude
states already outside any remaining route to the claimed terminal. -/
theorem cut {n k : ℕ} (hkn : k < n) {x : Node V R} (B : ℕ → Node V R → Prop)
    (hx : B n x)
    (back : ∀ i, k < i → i < n → ∀ u v, D.relay i u v → B (i+1) v → B i u)
    (blocked : ∀ u v, D.Chain k u → B (k+1) v → ¬ D.relay k u v) : ¬ D.Chain n x := by
  intro hc
  induction hc with
  | start => omega
  | @next i u v h r ih =>
    rcases (Nat.le_of_lt_succ hkn).eq_or_lt with he|hl
    · subst i
      exact blocked _ _ h hx r
    exact ih hl (back i hl (Nat.lt_succ_self _) u v r hx)
      (fun j hj hj' => back j hj (Nat.lt_succ_of_lt hj'))

theorem gap {n k : ℕ} (hkn : k < n) (x : Node V R)
    (h : ∀ u a, a ∈ D.offered k u.1 → D.transfer k u a = ∅) : ¬ D.Chain n x := by
  refine D.cut hkn (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ => trivial) ?_
  rintro u _ _ _ ⟨a,ha,hne,_⟩
  exact hne.ne_empty (h _ _ ha)

variable {V' R' E' : Type*} (D' : Record V' R' E')

def maps (f : Node V R → Node V' R') (e : E → E') :=
  f D.root = D'.root ∧
  ∀ n x a, a ∈ D.offered n x.1 →
    e a ∈ D'.offered n (f x).1 ∧
    ((D.transfer n x a).Nonempty → (D'.transfer n (f x) (e a)).Nonempty) ∧
    f (D.out n x a) = D'.out n (f x) (e a)

theorem preserves {f : Node V R → Node V' R'} {e : E → E'} (m : D.maps D' f e)
    {n : ℕ} {x : Node V R} (h : D.Chain n x) : D'.Chain n (f x) := by
  induction h with
  | start => rw [m.1]; exact .start
  | next _ r ih =>
    obtain ⟨a,ha,hne,rfl⟩ := r
    obtain ⟨h',hw,he⟩ := m.2 _ _ _ ha
    exact .next ih ⟨e a,h',hw hne,he.symm⟩

theorem equivariant (f : Node V R ≃ Node V' R') (e : E ≃ E')
    (m : D.maps D' f e) (l : D'.maps D f.symm e.symm)
    (n : ℕ) (x : Node V R) : D.Chain n x ↔ D'.Chain n (f x) :=
  ⟨D.preserves D' m,fun h => by simpa using D'.preserves D l h⟩

end Record
end RenewableSelfRevision.HistoricalCore.Rooted
