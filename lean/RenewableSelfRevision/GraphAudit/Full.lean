import RenewableSelfRevision.GraphAudit.Tree
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

def inside (R : S → S → Prop) (s : S) (k : Rates) (a : State S) :=
  ∀ i ∈ a.active, 0 < k.start ∧ Relation.ReflTransGen R s i

theorem stays {a : State S} {j : Tag S}
    (h : j ∈ enabled R s r E a) (hp : 0 < weight k j) (hi : inside R s k a) :
    inside R s k (move s a j) := by
  rw [mem] at h
  intro i hj
  cases j with
  | activate =>
    rcases mem_insert.mp hj with rfl|ha
    · exact ⟨hp,.refl⟩
    exact hi _ ha
  | gain l u =>
    rcases mem_insert.mp hj with hu|ha
    · rw [hu]
      exact ⟨(hi _ h.1).1,.tail (hi _ h.1).2 h.2.2⟩
    exact hi _ ha
  | lose w => exact hi _ (mem_of_mem_erase hj)
  | install => exact hi _ hj
  | credit => exact hi _ hj

def reachable (R : S → S → Prop) (s : S) (k : Rates) :=
  0 < k.start ∧ ∀ t, Relation.ReflTransGen R s t

theorem shut (hn : ¬reachable R s k) (r : S) (E : ℕ)
    (n : ℕ) {a : State S} (ha : inside R s k a) :
    curve R s r k E n a = 0 := by
  have he (b : State S) (hb : inside R s k b) : ¬ready E b := by
    intro ht
    have hu : ∀ i, i ∈ b.active := by rw [ht.1]; exact mem_univ
    exact hn ⟨(hb _ (hu s)).1,fun t => (hb _ (hu t)).2⟩
  induction n generalizing a with
  | zero => rw [curve,if_neg (he a ha)]
  | succ n ih =>
    rw [curve,if_neg (he a ha),sum_eq_zero,zero_div]
    intro j hj
    rcases (nonnegative k j).eq_or_lt with hz|hp
    · rw [←hz,zero_mul]
    rw [ih (stays hj hp ha),mul_zero]

theorem entry (R : S → S → Prop) (s r : S) (k : Rates) (E : ℕ) :
    0 < mass R s r k E (initial S) ↔ reachable R s k := by
  constructor
  · intro hm
    by_contra hn
    have hi : inside R s k (initial S) := by simp [inside,initial]
    unfold mass at hm
    simp_rw [fun n => shut hn r E n hi] at hm
    simp at hm
  rintro ⟨hs,hg⟩
  have hc := rate_pos k s
  have hi := k.hi
  have hg' := k.hg
  have hk := k.hc
  unfold rate at hc
  apply lt_of_lt_of_le _ ((build r k E hg).trans (le_mass _ _ _ _ _ _ _))
  unfold bound
  positivity

theorem closure (R : S → S → Prop) (s : S) :
    (∀ i, Relation.ReflTransGen R s i) ↔ levels R s (Fintype.card S) = univ := by
  rw [eq_univ_iff_forall]
  simp only [HistoricalFormation.closure]

def repair (R : S → S → Prop) (j : S) :=
  ∃ i ∈ univ.erase j, R i j

theorem endogen (s r : S) (i : S) (E : ℕ) (b : ℕ) :
    (∃ j, Tag.gain j i ∈ enabled R s r E ⟨univ.erase i,true,b⟩) ↔ repair R i := by
  simp [mem,repair]

theorem incoming (h : Relation.ReflTransGen R s r) (hd : r ≠ s) : repair R r := by
  obtain ⟨i,hi,j,hj,he⟩ := outgoing R s (A:=univ.erase r)
    (by simp [Ne.symm hd]) (notMem_erase r _) h
  have : j = r := by simpa using hj
  exact ⟨i,hi,this ▸ he⟩

theorem connects (h : ∀ i j, Relation.ReflTransGen R i j) (hd : r ≠ s) :
    (∀ j, repair R j) ∧ ∀ A : Finset S, A.Nonempty →
      extendsBy R A (Fintype.card S-A.card) univ := by
  constructor
  · intro j
    by_cases hj : j = s
    · subst j; exact incoming (h r s) hd.symm
    exact incoming (h s j) hj
  intro A ha
  obtain ⟨i,hi⟩ := ha
  exact expansion R i A hi (h i)

end RenewableSelfRevision.GraphAudit
