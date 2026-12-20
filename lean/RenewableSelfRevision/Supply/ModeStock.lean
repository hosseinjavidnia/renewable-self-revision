import RenewableSelfRevision.Supply.Project

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

abbrev Site (S : Type) (M : ℕ) := S × Bin M

def landing (i : Site S M) (z : Bool × E) : Site S M :=
  (D.dst z.2,⟨min M (i.2.val - (if z.1 then D.debit z.2 else 0) + D.add z.2),
    Nat.lt_succ_of_le (min_le_left _ _)⟩)

def legal (i : Site S M) (z : Bool × E) :=
  D.src z.2 = i.1 ∧ (z.1 = true → 0 < i.2.val)

def paidEdge (i : Site S M) (z : Bool × E) (j : Site S M) :=
  if D.legal i z ∧ D.landing i z = j then D.menu.p z else 0

omit [Fintype S] in
theorem support (i : Site S M) (z : Bool × E) (j : Site S M) :
    0 < D.paidEdge i z j ↔ D.legal i z ∧ D.landing i z = j := by
  unfold paidEdge
  split <;> simp_all [D.menu.pos]

theorem paid_total (i : Site S M) (z : Bool × E) :
    ∑ j, D.paidEdge i z j = if D.legal i z then D.menu.p z else 0 := by
  by_cases h : D.legal i z <;> simp [paidEdge,h]

omit [Fintype S] in
theorem landing_eq (i : Site S M) (z : Bool × E) (h : D.legal i z) (u : Unit) :
    ((D.landing i z).2.val:ℝ) = min (M:ℝ) ((i.2.val:ℝ)+D.menu.material z u) := by
  have hh : (if z.1 then D.debit z.2 else 0) ≤ i.2.val := by
    split
    next hz => exact (offer_le _).trans (h.2 hz)
    exact Nat.zero_le _
  simp [landing,Nat.cast_min,Nat.cast_sub hh,material,menu]
  ring_nf

def apparatus (M : ℕ) : D.menu.UnitLaw (Site S M) where
  mode i := i.1
  stock i _ := i.2.val
  weight := D.paidEdge
  nn := fun _ z _ => by
    change 0 ≤ D.paidEdge _ _ _
    unfold paidEdge
    split; exact (D.menu.pos z).le; exact le_rfl
  stocks := fun _ _ => Nat.cast_nonneg _
  bound i z := by rw [D.paid_total]; split; exact le_rfl; exact (D.menu.pos _).le
  faithful i z j he := by
    obtain ⟨hl,rfl⟩ := (D.support i z j).mp he
    exact ⟨hl.1,rfl⟩
  book i z j he u := by
    obtain ⟨hl,rfl⟩ := (D.support i z j).mp he
    rw [D.landing_eq i z hl u]
    exact min_le_right ..

theorem apparatus_replay (M : ℕ) : (D.apparatus M).Replay 1 M := by
  constructor
  · exact one_pos.le
  · rintro ⟨a,e⟩ u
    have hh : (D.debit e:ℝ) ≤ 1 := by exact_mod_cast offer_le (D.signal e)
    cases a <;> simp [material,menu] <;> linarith [Nat.cast_nonneg (α:=ℝ) (D.add e)]
  · intro i hi z hz
    have he : (1:ℝ) ≤ ↑i.2.val := hi ()
    exact (D.paid_total i z).trans (if_pos ⟨hz,fun _ => by exact_mod_cast he⟩)
  intro i _ z j he u
  obtain ⟨hl,rfl⟩ := (D.support i z j).mp he
  change min ((i.2.val:ℝ)+D.menu.material z u) _ ≤ ((D.landing i z).2.val:ℝ)
  rw [D.landing_eq i z hl u,min_comm]
  exact min_le_min (sub_le_self _ one_pos.le) le_rfl

def top (M : ℕ) (o : S) : Site S M := (o,⟨M,by omega⟩)
def active (i : Site S M) : Bool := decide (0 < i.2.val)

def models (o : S) : D.menu.Plant o (ℕ × ℕ × (ℕ → S → Bool)) where
  state l := Site S (2*l.1)
  law l := D.apparatus (2*l.1)
  start l := top (2*l.1) o
  mode _ := rfl
  strategy l := (D.apparatus (2*l.1)).calendar l.1 l.2.1 l.2.2

theorem realizes (o : S) : (D.models o).supports := by
  intro N _ d τ _
  refine ⟨(N,d,τ),1,↑(2*N),rfl,D.apparatus_replay _,?_,?_⟩
  · simp
  intro u
  change 2*1*(N:ℝ) ≤ ↑(2*N:ℕ)
  simp

end RenewableSelfRevision.Supply.Drive
