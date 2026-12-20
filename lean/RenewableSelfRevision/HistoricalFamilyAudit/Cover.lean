import RenewableSelfRevision.HistoricalFamilyAudit.Scaling

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Cover
open HistoricalFormation Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nontrivial V] {s : V}
  {R T : V → V → Prop}

/-- A return edge reaches the root from a different vertex. -/
theorem return_edge (s : V) (connected : ∀ i j,Relation.ReflTransGen R i j) :
    ∃ j,j ≠ s ∧ R j s := by
  obtain ⟨i,hi⟩ := exists_ne s
  obtain ⟨j,hj,k,hk,h⟩ := outgoing R i
    (A:=univ.erase s) (mem_erase.mpr ⟨hi,mem_univ _⟩) (notMem_erase _ _) (connected i s)
  have he : k=s := by simpa using hk
  exact ⟨j,(mem_erase.mp hj).1,he ▸ h⟩

omit [Nontrivial V] in
/-- Reach all partial configurations containing the root. When a single
vertex was removed from a full configuration, an added return also handles
the sole case in which the root is absent. -/
theorem repair (tree : ∀ j,Relation.ReflTransGen T s j) (j : V) (hj : j ≠ s)
    (A : Finset V) (ha : A ≠ univ) (good : s ∈ A ∨ A=univ.erase s) :
    ∃ x ∈ A,∃ y ∉ A,(T x y ∨ x=j ∧ y=s) ∧
      (Fintype.card V - (insert y A).card < Fintype.card V - A.card) ∧
      s ∈ insert y A := by
  have he : ∃ x ∈ A,∃ y ∉ A,(T x y ∨ x=j ∧ y=s) ∧ s ∈ insert y A := by
    rcases good with hs|hs
    · obtain ⟨t,ht⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr ha)
      obtain ⟨x,hx,y,hy,hxy⟩ := outgoing T s hs ht (tree t)
      exact ⟨x,hx,y,hy,Or.inl hxy,mem_insert_of_mem hs⟩
    · subst A
      exact ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,s,notMem_erase _ _,Or.inr ⟨rfl,rfl⟩,by simp⟩
  obtain ⟨x,hx,y,hy,he,hs⟩ := he
  refine ⟨x,hx,y,hy,he,?_,hs⟩
  have hh := card_le_univ (insert y A)
  rw [card_insert_of_notMem hy] at hh ⊢
  omega

/-- A rank with separate stages for unfinished support, unset label,
and remaining increments. -/
def rank (E missing : ℕ) (label : Option Bool) (balance : ℕ) : ℕ :=
  match label with
  | none => missing + 1 + E
  | some false => missing
  | some true => missing + (E-balance)

theorem progress (E k : ℕ) (u : Option Bool) (b : ℕ) :
    rank E k u b < rank E (k+1) u b ∧
    rank E 0 (some false) 0 < rank E 0 none 0 ∧
    rank E 0 (some true) 0 < rank E 0 none 0 ∧
    (b < E → rank E 0 (some true) (b+1) < rank E 0 (some true) b) ∧
    rank E 0 (some false) 0 = 0 ∧ rank E 0 (some true) E = 0 := by
  rcases u with _|(_|_) <;> simp [rank] <;> omega

end RenewableSelfRevision.HistoricalFamilyAudit.Cover
