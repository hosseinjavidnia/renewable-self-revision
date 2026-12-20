import RenewableSelfRevision.Chamber.Clock

/-! Tentative records are paid scratch. For this transaction the sole
path to a changed active parameter and registry is a charged commit.
An abort leaves the actual slots where they are. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

structure Store (V U : Type) where
  current : V
  scratch : U

structure Firmware (I J O V U : Type) where
  size : Store V U → ℕ
  commit : Set O
  propose : O → Store V U → State I J → V
  scratch : O → Store V U → State I J → U
  afm : Store V U → V → State I J → Prop
  vcm : Store V U → V → State I J → Prop
  screen : Store V U → V → State I J → Prop

namespace Firmware
variable {V U : Type} (f : Firmware I J O V U)

def changes (e : Event I J O) : Prop :=
  match e with
  | .reaction _ => False
  | .instruction _ _ o => o ∈ f.commit

def run (r : Step I J O) (m : Store V U) : Store V U :=
  match r.e with
  | .reaction _ => m
  | .instruction _ _ o =>
    ⟨if o ∈ f.commit then f.propose o m r.src else m.current,f.scratch o m r.src⟩

def approves (m : Store V U) (v : V) (x : State I J) :=
  f.afm m v x ∧ f.vcm m v x ∧ f.screen m v x

def accepted (r : Step I J O) (m : Store V U) (p : Price I J O) :=
  r.src.occupied = (f.size m : ℤ) ∧
  (out p r).occupied = (f.size (f.run r m) : ℤ) ∧
  (f.changes r.e → f.approves m (f.run r m).current r.src)

inductive Call (C : Capacity I J) (p : Price I J O) :
    State I J → Store V U → List (Step I J O) → State I J → Store V U → Prop
  | empty {z m} (hs : z.occupied = (f.size m : ℤ)) :
      Call C p z m [] z m
  | next {m n l r z} (hr : Enabled C p r) (ha : f.accepted r m p)
      (ht : Call C p (out p r) (f.run r m) l z n) :
      Call C p r.src m (r::l) z n

variable {f} {m n : Store V U}
theorem fixed (h : ¬ f.changes s.e) : (f.run s m).current = m.current := by
  obtain ⟨z,c,e⟩ := s
  cases e with
  | reaction => rfl
  | instruction _ _ o =>
    have hh : o ∉ f.commit := h
    simp [run,hh]

theorem Call.paid (h : f.Call C p x m w y n) :
    Steps C p x w y ∧ x.occupied = (f.size m : ℤ) ∧ y.occupied = (f.size n : ℤ) := by
  induction h with
  | empty hs => exact ⟨.nil _,hs,hs⟩
  | next hr ha _ ih => exact ⟨.cons hr ih.1,ha.1,ih.2.2⟩

theorem Call.abort (h : f.Call C p x m w y n) (hp : ∀ r ∈ w, ¬ f.changes r.e) :
    n.current = m.current ∧
    (f.size n : ℤ) = (f.size m : ℤ) + (w.map (delta p)).sum ∧
    y.work + tally (physical p) w + tally (billed p .learn) w + tally (billed p .control) w =
      x.work + tally takes w := by
  obtain ⟨hs,hx,hy⟩ := h.paid
  refine ⟨?_,by rw [← hx,← hy,memory hs],work hs⟩
  clear hx hy hs
  induction h with
  | empty => rfl
  | next _ _ _ ih =>
    rw [List.forall_mem_cons] at hp
    exact (ih hp.2).trans (fixed hp.1)

theorem Call.authorized (h : f.Call C p x m w y n) (hc : Charged p)
    (hne : n.current ≠ m.current) :
    ∃ r ∈ w, ∃ d : Store V U, f.changes r.e ∧ Enabled C p r ∧ 0 < cost p r.c r.e ∧
      (f.run r d).current = n.current ∧ f.approves d n.current r.src := by
  induction h with
  | empty => exact absurd rfl hne
  | @next m n l r z hr ha _ ih =>
    by_cases he : n.current = (f.run r m).current
    · have hch : f.changes r.e := by
        by_contra hb
        exact hne (he.trans (fixed hb))
      refine ⟨r,List.mem_cons_self,m,hch,hr,?_,he.symm,he.symm ▸ ha.2.2 hch⟩
      obtain ⟨x,c,e⟩ := r
      cases e with
      | reaction => exact hch.elim
      | instruction _ _ o => exact hc.debit o
    obtain ⟨s',hs',ht⟩ := ih he
    exact ⟨s',List.mem_cons_of_mem _ hs',ht⟩

end Firmware
end RenewableSelfRevision.Chamber
