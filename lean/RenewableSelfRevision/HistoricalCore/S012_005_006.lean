import RenewableSelfRevision.HistoricalCore.S012_001_004

/-! Strict ancestry uses material occurrence vertices (including time).
Retentions are unary edges. The edge relation includes real resource
and joint guard tests, and excludes active external production. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Set

structure Genealogy (V : Type*) where
  roots : Set V
  edges : V → Set V → Prop

namespace Genealogy
variable {V W : Type*} (G : Genealogy V)

inductive Mark (strict : Bool) : V → Prop
  | start {x} : x ∈ G.roots → Mark strict x
  | build {x P} : G.edges x P → (strict = true → P.Nonempty) →
      (∀ y ∈ P, Mark strict y) → Mark strict x

def Closed (strict : Bool) (D : Set V) :=
  G.roots ⊆ D ∧ ∀ x P, G.edges x P → (strict = true → P.Nonempty) → P ⊆ D → x ∈ D

theorem least (s : Bool) :
    G.Closed s {x | G.Mark s x} ∧ ∀ D, G.Closed s D → {x | G.Mark s x} ⊆ D := by
  refine ⟨⟨fun _ h => .start h,fun _ _ h n m => .build h n (fun _ a => m a)⟩,?_⟩
  intro D h x hx
  change G.Mark s x at hx
  induction hx with
  | start a => exact h.1 a
  | build a b _ ih => exact h.2 _ _ a b (fun y hy => ih y hy)

/-- A new organizational component has a genuine required ancestral parent. -/
theorem parent {x : V} (hx : G.Mark true x) (h : x ∉ G.roots) :
    ∃ P, G.edges x P ∧ P.Nonempty ∧ P ⊆ {y | G.Mark true y} := by
  cases hx with
  | start a => exact (h a).elim
  | build a b c => exact ⟨_,a,b rfl,fun _ h => c _ h⟩

theorem ancestral {x : V} (hx : G.Mark true x) :
    ∃ a ∈ G.roots, Relation.ReflTransGen (fun u v => ∃ P, G.edges v P ∧ u ∈ P) a x := by
  induction hx with
  | start a => exact ⟨_,a,.refl⟩
  | build h b _ ih =>
    obtain ⟨y,hy⟩ := b rfl
    obtain ⟨a,ha,hr⟩ := ih y hy
    exact ⟨a,ha,hr.tail ⟨_,h,hy⟩⟩

def beside : Genealogy Bool :=
  ⟨{false},fun x P => x = true ∧ P = ∅⟩

theorem remnant :
    beside.Mark false false ∧ beside.Mark false true ∧
    beside.Mark true false ∧ ¬ beside.Mark true true := by
  refine ⟨.start rfl,.build (P:=∅) ⟨rfl,rfl⟩ (by simp) (by simp),.start rfl,?_⟩
  intro h
  obtain ⟨P,hP,hne,_⟩ := beside.parent h (by simp [beside])
  exact hne.ne_empty hP.2

/-- Only organizational parents are traced. The full physical dependencies
can contain nonorganizational inputs. -/
def Maps (H : Genealogy W) (e : V ≃ W) :=
  (∀ a ∈ G.roots, e a ∈ H.roots) ∧
  ∀ x P, G.edges x P → H.edges (e x) (e '' P)

theorem maps {H : Genealogy W} {e : V ≃ W} (m : G.Maps H e)
    {s : Bool} {x : V} (hx : G.Mark s x) : H.Mark s (e x) := by
  induction hx with
  | start a => exact .start (m.1 _ a)
  | build h b _ ih =>
    refine .build (m.2 _ _ h) (fun hs => (b hs).image e) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ih z hz

theorem equivariant {H : Genealogy W} {e : V ≃ W}
    (m : G.Maps H e) (l : H.Maps G e.symm) (s : Bool) (x : V) :
    G.Mark s x ↔ H.Mark s (e x) :=
  ⟨G.maps m,fun h => by simpa using H.maps l h⟩

/-- Each cut includes a nonempty jointly sufficient support for that cut's
claim, with the terminal organization fixed by the final witness menu.
A dormant witness includes the registered forward restart segment. -/
def Certified {T : Type*} (B : T → Set (Set V)) :=
  ∀ t, ∃ A ∈ B t, A.Nonempty ∧ ∀ x ∈ A, G.Mark true x

theorem preserves {H : Genealogy W} {e : V ≃ W} (m : G.Maps H e)
    {T U : Type*} {B : T → Set (Set V)} {C : U → Set (Set W)} (f : T ≃ U)
    (h : ∀ t A, A ∈ B t → e '' A ∈ C (f t)) (c : G.Certified B) : H.Certified C := by
  intro u
  obtain ⟨t,rfl⟩ := f.surjective u
  obtain ⟨A,hA,hne,d⟩ := c t
  refine ⟨_,h t A hA,hne.image e,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact G.maps m (d a ha)

theorem broken {T : Type*} (B : T → Set (Set V)) (t : T)
    (h : ∀ A ∈ B t, ∃ x ∈ A, ¬ G.Mark true x) : ¬ G.Certified B := by
  intro c
  obtain ⟨A,hA,_,d⟩ := c t
  obtain ⟨x,hx,hb⟩ := h A hA
  exact hb (d x hx)

end Genealogy

def InternalRevision {G V T I : Type*} (A : Assay G) (ε : ℝ)
    (g : Genealogy V) (w : T → Set (Set V)) (q : I → Account)
    (cap : ℝ) (last : I) (internal : Prop) :=
  internal ∧ A.tests ε ∧ Account.accepted q cap ∧ 0 < (q last).revision ∧ g.Certified w

theorem renameRevision {G G' V V' T T' I I' : Type*} {A : Assay G}
    {g : Genealogy V} {g' : Genealogy V'} {w : T → Set (Set V)} {w' : T' → Set (Set V')}
    {q : I → Account} {q' : I' → Account} {cap ε : ℝ} {last : I} {internal : Prop}
    (f : G ≃ G') (e : V ≃ V') (t : T ≃ T') (i : I ≃ I')
    (hg : g.Maps g' e) (hw : ∀ s P, P ∈ w s → e '' P ∈ w' (t s))
    (hq : ∀ j, q' (i j) = q j) (h : InternalRevision A ε g w q cap last internal) :
    InternalRevision (A.transport f) ε g' w' q' cap (i last) internal := by
  refine ⟨h.1,(A.rename f _).mpr h.2.1,?_,by rw [hq]; exact h.2.2.2.1,g.preserves hg t hw h.2.2.2.2⟩
  intro j
  obtain ⟨k,rfl⟩ := i.surjective j
  rw [hq]
  exact h.2.2.1 k

end RenewableSelfRevision.HistoricalCore
