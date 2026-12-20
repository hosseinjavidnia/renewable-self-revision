import RenewableSelfRevision.HistoricalCore.S012_007_010
import RenewableSelfRevision.Renewal.Series

/-! S12.17. Separate-path production and retention. Only a genuine
passive retention can be recorded with no parents. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Parents
open Set
open scoped Classical

variable {V : Type} (edge : V → Set V → Prop) (U : Set V)

def prune (X : Set V) := {i | i ∈ X ∧ ∃ P, edge i P ∧ P ⊆ X}
def stages : ℕ → Set V
  | 0 => U
  | n+1 => prune edge (stages n)

theorem monotone : Monotone (prune edge) := by
  rintro X Y h i ⟨hi,P,he,hp⟩
  exact ⟨h hi,P,he,hp.trans h⟩

theorem descending : Antitone (stages edge U) :=
  antitone_nat_of_succ_le (fun _ _ h => h.1)

variable [Fintype V]
def kernel := stages edge U U.toFinset.card

theorem fixed : prune edge (kernel edge U) = kernel edge U :=
  Test.stable (F:=prune edge) (fun _ => rfl) (descending edge U)

theorem inside : kernel edge U ⊆ U := descending edge U (Nat.zero_le _)

theorem greatest {W : Set V} (hu : W ⊆ U) (h : W ⊆ prune edge W) : W ⊆ kernel edge U := by
  suffices hh : ∀ n : ℕ, W ⊆ stages edge U n from hh _
  intro n
  induction n with
  | zero => exact hu
  | succ n ih => exact h.trans (monotone edge ih)

theorem cycle (hn : (kernel edge U).Nonempty)
    (h : ∀ x ∈ kernel edge U, ¬edge x ∅) :
    ∃ (v : ℕ → V) (i j : ℕ), i < j ∧ v i = v j ∧
      ∀ k, v k ∈ kernel edge U ∧ ∃ P, edge (v k) P ∧ P ⊆ kernel edge U ∧ v (k+1) ∈ P := by
  let W := kernel edge U
  have pick (x : W) : ∃ y : W, ∃ P, edge x P ∧ P ⊆ W ∧ y.val ∈ P := by
    have hh : x.val ∈ prune edge W := (fixed edge U).ge x.2
    obtain ⟨P,hP,hsub⟩ := hh.2
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr
      (show P ≠ ∅ from fun e => h _ x.2 (e ▸ hP))
    exact ⟨⟨y,hsub hy⟩,P,hP,hsub,hy⟩
  choose parent hp using pick
  obtain ⟨x,hx⟩ := hn
  let f : ℕ → W := fun n => parent^[n] ⟨x,hx⟩
  obtain ⟨i,j,hij,_,he⟩ := Renewal.path_repeats f
  refine ⟨fun n => (f n).val,i,j,hij,congrArg Subtype.val he,fun k => ⟨(f k).2,?_⟩⟩
  simpa only [f,Function.iterate_succ_apply'] using hp (f k)

/-- A deletion matters precisely when some previously retained role loses
all its witnesses with parents in the original kernel. -/
theorem deletion (smaller : V → Set V → Prop)
    (h : ∀ x P, smaller x P → edge x P) :
    kernel smaller U = kernel edge U ↔
      ∀ x ∈ kernel edge U, ∃ P, smaller x P ∧ P ⊆ kernel edge U := by
  constructor
  · intro he
    rw [←he]
    exact fun _ hx => ((fixed smaller U).ge hx).2
  intro hp
  apply Subset.antisymm
  · apply greatest _ _ (inside smaller U)
    intro x hx
    obtain ⟨P,ha,hs⟩ := ((fixed smaller U).ge hx).2
    exact ⟨hx,P,h x P ha,hs⟩
  exact greatest _ _ (inside edge U) (fun _ hx => ⟨hx,hp _ hx⟩)

end RenewableSelfRevision.HistoricalCore.Parents
