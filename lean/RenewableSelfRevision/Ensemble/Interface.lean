import RenewableSelfRevision.Ensemble.Installation

open Finset
namespace RenewableSelfRevision.Ensemble

/-- Raw input words include private bits and receipts. The permitted
language is read from the specification state, including phase. Failed
or missing candidate actions emit a dedicated output when needed. -/
structure Interface (S A O : Type*) where
  reset : S
  allow : S → A → Bool
  next : S → A → S
  observe : S → A → O

namespace Interface
variable {S T A O : Type*}
    (P : Interface S A O) (Q : Interface T A O)

def edge (z : S × T) (a : A) := (P.next z.1 a,Q.next z.2 a)
def matched (z : S × T) (a : A) :=
  Q.allow z.2 a = true ∧ P.observe z.1 a = Q.observe z.2 a

def safe (z : S × T) : List A → Prop
  | [] => True
  | a::w => P.allow z.1 a → matched P Q z a ∧ safe (edge P Q z a) w

def compatible := ∀ w, safe P Q (P.reset,Q.reset) w

variable [Fintype S] [Fintype T] [Fintype A] [DecidableEq S] [DecidableEq T]

def grow (s : Finset (S × T)) : Finset (S × T) :=
  s ∪ (s.biUnion fun z => (univ.filter fun a => P.allow z.1 a).image (edge P Q z))

def search : ℕ → Finset (S × T)
  | 0 => {(P.reset,Q.reset)}
  | n+1 => grow P Q (search n)

def pairs := search P Q (Fintype.card S * Fintype.card T)

omit [Fintype S] [Fintype T] in
theorem grow_le (s : Finset (S × T)) : s ⊆ grow P Q s := subset_union_left

omit [Fintype S] [Fintype T] in
theorem extend (s : Finset (S × T)) {z : S × T} {a : A} (hz : z ∈ s)
    (ha : P.allow z.1 a) : edge P Q z a ∈ grow P Q s :=
  mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_image.mpr
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩⟩))

omit [Fintype S] [Fintype T] in
theorem growth (n : ℕ) :
    grow P Q (search P Q n) = search P Q n ∨ n < (search P Q n).card := by
  induction n with
  | zero => right; simp [search]
  | succ n ih =>
    rcases ih with h|h
    · left; rw [search,h,h]
    by_cases h' : grow P Q (search P Q n) = search P Q n
    · left; rw [search,h',h']
    right
    have hh := card_lt_card (show search P Q n ⊂ grow P Q (search P Q n)
      from ⟨grow_le ..,fun ht => h' (Subset.antisymm ht (grow_le ..))⟩)
    rw [search]
    omega

theorem fixed : grow P Q (pairs P Q) = pairs P Q := by
  rcases growth P Q (Fintype.card S * Fintype.card T) with h|h
  · exact h
  have he := card_le_univ (pairs P Q)
  rw [Fintype.card_prod] at he
  exact False.elim ((not_lt.mpr he) h)

omit [Fintype S] [Fintype T] in
theorem preserving (h : compatible P Q) (n : ℕ) (z : S × T) (hz : z ∈ search P Q n) :
    ∀ w, safe P Q z w := by
  induction n generalizing z with
  | zero => rw [search,mem_singleton] at hz; rw [hz]; exact h
  | succ n ih =>
    rw [search,grow] at hz
    rcases mem_union.mp hz with he|he
    · exact ih z he
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    intro w
    have hd := ih y hy (a::w)
    rw [safe] at hd
    exact (hd (mem_filter.mp ha).2).2

def accepts [DecidableEq O] : Bool :=
  decide (∀ z ∈ pairs P Q, ∀ a : A, P.allow z.1 a = false ∨
    (Q.allow z.2 a ∧ P.observe z.1 a = Q.observe z.2 a))

theorem test [DecidableEq O] : accepts P Q ↔ compatible P Q := by
  simp only [accepts,decide_eq_true_eq]
  constructor
  · intro h
    have hx : ∀ n : ℕ, (P.reset,Q.reset) ∈ search P Q n := by
      intro n
      induction n with
      | zero => simp [search]
      | succ _ ih => exact grow_le P Q _ ih
    suffices ∀ z ∈ pairs P Q, ∀ w, safe P Q z w from this _ (hx _)
    intro z hz w
    induction w generalizing z with
    | nil => exact True.intro
    | cons a w ih =>
      rw [safe]
      intro ha
      have hh := extend P Q (pairs P Q) hz ha
      rw [fixed] at hh
      exact ⟨(h z hz a).resolve_left (by simp [ha]),ih _ hh⟩
  intro h z hz a
  by_cases ha : P.allow z.1 a
  · right
    have he := preserving P Q h _ z hz [a]
    rw [safe] at he
    exact (he ha).1
  exact Or.inl (by simpa using ha)
end Interface
end RenewableSelfRevision.Ensemble
