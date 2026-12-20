import RenewableSelfRevision.Hardware.Tracks

namespace RenewableSelfRevision.Hardware.Tape

/-- Left, hold and right encoded by 0,1,2. Raw serial ports touch only
the first cell. A multiple-bit symbol is any fixed finite alphabet. -/
abbrev Dir := Fin 3
abbrev Word (A Q : Type*) := A × Option Q
abbrev Stage (A Q : Type*) := A × (Dir → Option Q)
abbrev Rule (A Q I : Type*) := Q → A → Bool → Bool → Option I → A × Q × Dir

variable {A Q I : Type*}

def shift (left right : Bool) (dir : Dir) : Dir :=
  if dir = 0 ∧ !left ∨ dir = 2 ∧ !right then 1 else dir

def load (f : Rule A Q I) (w : Word A Q) (left right : Bool) (raw : Option I) : Stage A Q :=
  match w.2 with
  | none => (w.1,fun _ => none)
  | some q =>
    let cmd := f q w.1 left right (if left then none else raw)
    (cmd.1,fun d => if d = shift left right cmd.2.2 then some cmd.2.1 else none)

def catchHead (x : Stage A Q) (l r : Option (Stage A Q)) : Word A Q :=
  (x.1, (x.2 1).or ((l.bind (fun y => y.2 2)).or (r.bind (fun y => y.2 0))))

def before (i : ℕ) := decide (0 < i)
def after (n i : ℕ) := decide (i+1 < n)

def initial (blank : A) (q : Q) (predecessor : Bool) : Word A Q :=
  (blank, if predecessor then none else some q)

def pack (t : ℕ → A) (p : ℕ) (q : Q) (i : ℕ) : Word A Q :=
  (t i,if i = p then some q else none)

theorem unique (blank : A) (q : Q) (i : ℕ) :
    initial blank q (before i) = pack (fun _ => blank) 0 q i := by
  simp [initial,before,pack]
  split <;> split <;> first | rfl | omega

def stage (f : Rule A Q I) (n : ℕ) (raw : I) (w : ℕ → Word A Q) (i : ℕ) :=
  load f (w i) (before i) (after n i) (some raw)

def collect (g : ℕ → Stage A Q) (n i : ℕ) :=
  catchHead (g i) (if 0 < i then some (g (i-1)) else none)
    (if i+1 < n then some (g (i+1)) else none)

def target (p : ℕ) (d : Dir) := if d = 0 then p-1 else if d = 2 then p+1 else p

def send (p : ℕ) (d : Dir) (q : Q) (i : ℕ) := fun dir : Dir =>
  if i = p ∧ dir = d then some q else none

theorem hop {n p i : ℕ} (hp : p < n) (d : Dir) (q : Q) (t : ℕ → A)
    (hleft : d = 0 → 0 < p) (hright : d = 2 → p+1 < n) :
    target p d < n ∧
    collect (fun j => (t j,send p d q j)) n i = pack t (target p d) q i := by
  have h01 : (0:Dir) ≠ 1 := by decide
  have h02 : (0:Dir) ≠ 2 := by decide
  have h12 : (1:Dir) ≠ 2 := by decide
  rcases (show ∀ d : Dir, d = 0 ∨ d = 1 ∨ d = 2 by decide) d with rfl|rfl|rfl
  all_goals unfold send collect catchHead pack target
  all_goals simp [h02,h12,Ne.symm h01,Ne.symm h02] at hleft hright ⊢
  all_goals split_ifs <;> simp [h01,h02,Ne.symm h02,Ne.symm h12,Option.or]
  all_goals try split_ifs
  all_goals first | omega | simp_all

theorem staged (f : Rule A Q I) (n p : ℕ) (q : Q) (raw : I) (t : ℕ → A) :
    let cmd := f q (t p) (before p) (after n p) (if before p then none else some raw)
    let d := shift (before p) (after n p) cmd.2.2
    stage f n raw (pack t p q) =
      fun i => (Function.update t p cmd.1 i,send p d cmd.2.1 i) := by
  unfold send
  funext i
  by_cases h : i = p
  · subst i
    simp [stage,pack,load]
  simp [stage,pack,load,h]

theorem single (f : Rule A Q I) {n p : ℕ} (hp : p < n) (q : Q) (raw : I) (t : ℕ → A) :
    let cmd := f q (t p) (before p) (after n p) (if before p then none else some raw)
    let d := shift (before p) (after n p) cmd.2.2
    target p d < n ∧
    collect (stage f n raw (pack t p q)) n =
      pack (Function.update t p cmd.1) (target p d) cmd.2.1 := by
  intro cmd d
  have hl : d = 0 → 0 < p := by
    intro he
    by_contra hh
    simp only [d,shift,before,decide_eq_false hh] at he
    split at he <;> simp_all
  have hr : d = 2 → p+1 < n := by
    intro he
    by_contra hh
    simp only [d,shift,after,decide_eq_false hh] at he
    split at he <;> simp_all
  have step (i : ℕ) := hop (i := i) hp d cmd.2.1 (Function.update t p cmd.1) hl hr
  refine ⟨(step 0).1,?_⟩
  rw [staged]
  exact funext fun i => (step i).2

end RenewableSelfRevision.Hardware.Tape

