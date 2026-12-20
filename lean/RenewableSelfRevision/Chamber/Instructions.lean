import RenewableSelfRevision.Chamber.Accounting

/-! Reindex the trace by actual reaction and instruction counts. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}
open Finset

def hit {T : Type} (id : Option T) (u : T) : ℕ := if id = some u then 1 else 0
def counts {T : Type} (id : Step I J O → Option T) (w : List (Step I J O)) (u : T) :=
  tally (fun e => hit (id e) u) w

theorem grouped {T : Type} [Fintype T] {R : Type} [Semiring R]
    (id : Step I J O → Option T) (b : T → R) :
    (∑ i, b i * (counts id w i : R)) =
      (w.map (fun r => (id r).elim 0 b)).sum := by
  induction w with
  | nil => simp [counts,tally]
  | cons r l ih =>
    simp only [counts,tally,List.map_cons,List.sum_cons,Nat.cast_add,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
    cases id r <;> simp [hit]

def channel (r : Step I J O) : Option (I × Label I J) :=
  match r.e with
  | .reaction u => some (r.c,u)
  | .instruction .. => none

def op (r : Step I J O) : Option O :=
  match r.e with
  | .instruction _ _ o => some o
  | .reaction _ => none

def transaction (k : ℕ) (r : Step I J O) : Option O :=
  match r.e with
  | .instruction _ n o => if k = n then some o else none
  | .reaction _ => none

def issued (k : ℕ) (p : Price I J O) (g : Kind) (r : Step I J O) : ℕ :=
  match r.e with
  | .instruction _ n _ => if k = n then billed p g r else 0
  | .reaction _ => 0

theorem one_transaction [Fintype O] (k : ℕ) (p : Price I J O) (w : List (Step I J O)) :
    tally (issued k p .learn) w + tally (issued k p .control) w =
      ∑ i, p.debit i * counts (transaction k) w i := by
  have he := grouped (w:=w) (transaction k) p.debit
  simp only [Nat.cast_id] at he
  rw [he]
  clear he
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [tally,List.map_cons,List.sum_cons]
    obtain ⟨x,c,e⟩ := r
    cases e with
    | reaction => simp [transaction,issued]
    | instruction g n o =>
      cases g <;> by_cases he : k = n <;> simp [issued,transaction,he,billed] <;> omega

theorem slots_exact [Fintype O] (h : Steps C p x w y) :
    y.occupied = x.occupied + ∑ i, p.slots i * (counts op w i : ℤ) := by
  rw [memory h,grouped]
  have he (r : Step I J O) : delta p r = (op r).elim 0 p.slots := by
    obtain ⟨x,c,e⟩ := r
    cases e <;> rfl
  rw [funext he]

theorem reaction_account [Fintype I] [Fintype J] (p : Price I J O) (w : List (Step I J O)) :
    (∑ r : I × Label I J, fee p r.1 r.2 * counts channel w r) = tally (physical p) w := by
  have he := grouped (w:=w) channel (fun r => fee p r.1 r.2)
  have he' : (fun r : Step I J O => (channel r).elim 0
      (fun i => fee p i.1 i.2)) = physical p := by
    funext r
    obtain ⟨x,c,e⟩ := r
    cases e <;> rfl
  simpa only [he',tally,Nat.cast_id] using he

theorem instruction_account [Fintype O] (p : Price I J O) (w : List (Step I J O)) :
    (∑ i, p.debit i * counts op w i) =
      tally (billed p .learn) w + tally (billed p .control) w := by
  have he := grouped (w:=w) op p.debit
  simp only [Nat.cast_id] at he
  rw [he]
  clear he
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [tally,List.map_cons,List.sum_cons]
    obtain ⟨x,c,e⟩ := r
    cases e with
    | reaction => simp [op,billed]
    | instruction k n o => cases k <;> simp [op,billed] <;> omega

theorem exact_charges [Fintype I] [Fintype J] [Fintype O] (h : Steps C p x w y) :
    y.work + (∑ r : I × Label I J, fee p r.1 r.2 * counts channel w r) +
      (∑ i, p.debit i * counts op w i) = x.work + tally takes w := by
  rw [reaction_account,instruction_account,← add_assoc,work h]

end RenewableSelfRevision.Chamber
