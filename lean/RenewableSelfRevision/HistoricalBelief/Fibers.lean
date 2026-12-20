import RenewableSelfRevision.HistoricalBelief.Draw

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Construction
open MeasureTheory Set Sampler
open scoped Classical
variable {S A O : Type*}

def old (S A O : Type*) (n : ℕ) : Set (Root S A O) :=
  {z | match z with | none => True | some (w,_) => w.length < n}

def cell : List (A × O) → S → Set (Tape S A O)
  | [],i => draw none (.inl i)
  | (a,o)::h,j => ⋃ i,cell h i ∩ draw (some (h,i)) (.inr (a,.inl (o,j)))

def reply (n : ℕ) (a : A) (s : Response S O) : Set (Tape S A O) :=
  ⋃ w : Fin n → A × O,⋃ i,cell (List.ofFn w) i ∩
    draw (some (List.ofFn w,i)) (.inr (a,s))

def act (S O : Type*) (n : ℕ) (a : A) : Set (Tape S A O) := ⋃ s,reply n a s
def hit (S A O : Type*) (n : ℕ) : Set (Tape S A O) := ⋃ a,reply n a (.inr true)

variable {h g : List (A × O)} {i j : S} {x : Tape S A O} {a b : A} {o : O} {n : ℕ}
    {s t : Response S O}

theorem unique (hl : h.length=g.length) (hx : x ∈ cell h i) (hy : x ∈ cell g j) :
    h=g ∧ i=j := by
  induction h generalizing g i j with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hl.symm
    subst g
    simp [cell,draw] at hx hy
    exact ⟨rfl,Sum.inl.inj (hx.symm.trans hy)⟩
  | cons p h ih =>
    obtain ⟨a,o⟩ := p
    cases g with
    | nil => simp at hl
    | cons q g =>
      obtain ⟨b,y⟩ := q
      simp only [cell,mem_iUnion,mem_inter_iff,draw,mem_setOf_eq] at hx hy
      obtain ⟨k,hk,hk'⟩ := hx
      obtain ⟨l,hl',hl''⟩ := hy
      obtain ⟨rfl,rfl⟩ := ih (by simpa using hl) hk hl'
      have hs := hk'.symm.trans hl''
      simp at hs
      simp [hs]

theorem member : x ∈ reply n a s ↔
    ∃ h : List (A × O),h.length=n ∧ ∃ i,x ∈ cell h i ∧ x (some (h,i))=.inr (a,s) := by
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact ⟨_,List.length_ofFn,mem_iUnion.mp hw⟩
  rintro ⟨w,rfl,i,hi,hu⟩
  apply mem_iUnion.mpr
  refine ⟨w.get,?_⟩
  rw [List.ofFn_get]
  exact mem_iUnion.mpr ⟨i,hi,hu⟩

theorem single (hx : x ∈ reply n a s) (hy : x ∈ reply n b t) : a=b ∧ s=t := by
  obtain ⟨w,hw,i,hi,hu⟩ := member.mp hx
  obtain ⟨v,hv,j,hj,hv'⟩ := member.mp hy
  obtain ⟨rfl,rfl⟩ := unique (hw.trans hv.symm) hi hj
  exact Prod.mk.inj (Sum.inr.inj (hu.symm.trans hv'))

theorem past (h : List (A × O)) (p : A × O) (j : S) :
    cell (p::h) j ⊆ ⋃ i,cell h i := by
  obtain ⟨a,o⟩ := p
  rw [cell]
  exact iUnion_mono fun _ => inter_subset_left

theorem next :
    cell h i ∩ cell ((a,o)::h) j =
    cell h i ∩ draw (some (h,i)) (.inr (a,.inl (o,j))) := by
  ext x
  rw [cell]
  constructor
  · rintro ⟨hi,hj⟩
    obtain ⟨k,hk,hu⟩ := mem_iUnion.mp hj
    obtain rfl := (unique rfl hi hk).2
    exact ⟨hi,hu⟩
  rintro ⟨hi,hu⟩
  exact ⟨hi,mem_iUnion.mpr ⟨i,hi,hu⟩⟩

theorem terminal :
    act S O h.length a ∩ (cell h i ∩ hit S A O h.length) =
      cell h i ∩ draw (some (h,i)) (.inr (a,.inr true)) := by
  ext x
  constructor
  · rintro ⟨ha,hi,ht⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp ha
    obtain ⟨b,hb⟩ := mem_iUnion.mp ht
    obtain rfl := (single hs hb).1
    obtain ⟨w,hw,j,hj,hu⟩ := member.mp hb
    obtain ⟨rfl,rfl⟩ := unique hw.symm hi hj
    exact ⟨hi,hu⟩
  rintro ⟨hi,hu⟩
  have he : x ∈ reply h.length a (.inr true) := member.mpr ⟨h,rfl,i,hi,hu⟩
  exact ⟨mem_iUnion.mpr ⟨_,he⟩,hi,mem_iUnion.mpr ⟨_,he⟩⟩

theorem stop (n : ℕ) : Disjoint (hit S A O n)
    (⋃ w : Fin (n+1) → A × O,⋃ i,cell (List.ofFn w) i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  rw [List.ofFn_succ] at hj
  generalize w 0=p at hj
  obtain ⟨b,y⟩ := p
  rw [cell] at hj
  obtain ⟨i,hi,hu⟩ := mem_iUnion.mp hj
  have he : x ∈ reply n b (.inl (y,j)) := member.mpr ⟨_,List.length_ofFn,i,hi,hu⟩
  exact Sum.inr_ne_inl (single ha he).2

end RenewableSelfRevision.HistoricalBelief.Construction
