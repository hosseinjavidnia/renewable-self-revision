import RenewableSelfRevision.Boundary.Menu

/-! Finite observed histories, most recent receipt first. The carried
mass can be a measure on any hidden state space. A legal tree is a
function of receipts and commands only. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open Finset
open scoped Classical

abbrev History (A O : Type*) := List (A × O)

inductive Tree (A O : Type*) : ℕ → Type _
  | stop : Tree A O 0
  | issue {n} : A → (O → Tree A O n) → Tree A O (n+1)

structure Plant (A O X : Type*) where
  menu : History A O → Menu A
  advance : History A O → A → O → X → X
  terminal : History A O → X → ℝ

namespace Plant
variable {A O X : Type*} (P : Plant A O X) {n : ℕ}

def legal : {n : ℕ} → Tree A O n → History A O → Prop
  | _, .stop, _ => True
  | _, .issue a t, H => a ∈ (P.menu H).allowed ∧ ∀ o, legal (t o) ((a,o)::H)

variable [Fintype O]

def evaluate : {n : ℕ} → Tree A O n → History A O → X → ℝ
  | _, .stop, H, x => P.terminal H x
  | _, .issue a t, H, x => ∑ o, evaluate (t o) ((a,o)::H) (P.advance H a o x)

def relaxed : ℕ → History A O → X → ℝ
  | 0, H, x => P.terminal H x
  | n+1, H, x => (P.menu H).best fun a => ∑ o, relaxed n ((a,o)::H) (P.advance H a o x)

theorem domination {t : Tree A O n} {H : History A O} (h : P.legal t H) (x : X) :
    P.evaluate t H x ≤ P.relaxed n H x := by
  induction t generalizing H x with
  | stop => exact le_rfl
  | @issue n a t ih =>
    rw [legal] at h
    rw [evaluate,relaxed]
    exact (sum_le_sum (fun o _ => ih o (h.2 o) (P.advance H a o x))).trans
      ((P.menu H).available (fun b => ∑ o, P.relaxed n ((b,o)::H) (P.advance H b o x)) h.1)

theorem exact_tree (n : ℕ) (H : History A O) (x : X) :
    ∃ t : Tree A O n, P.legal t H ∧ P.evaluate t H x = P.relaxed n H x := by
  induction n generalizing H x with
  | zero => exact ⟨.stop,by simp [legal],by simp [evaluate,relaxed]⟩
  | succ n ih =>
    rw [relaxed]
    obtain ⟨a,ha,he⟩ := (P.menu H).attained
      (fun a => ∑ o, P.relaxed n ((a,o)::H) (P.advance H a o x))
    choose t ht ht' using fun o => ih ((a,o)::H) (P.advance H a o x)
    refine ⟨.issue a t,?_,?_⟩
    · rw [legal]
      exact ⟨ha,ht⟩
    rw [evaluate,he]
    exact sum_congr rfl fun o _ => ht' o

theorem value (n : ℕ) (H : History A O) (x : X) :
    IsGreatest {v | ∃ t : Tree A O n, P.legal t H ∧ P.evaluate t H x = v}
      (P.relaxed n H x) := by
  refine ⟨P.exact_tree n H x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact P.domination ht x

theorem random_choice {H : History A O} {p : A → ℝ}
    (hn : ∀ a ∈ (P.menu H).allowed, 0 ≤ p a) (ht : ∑ a ∈ (P.menu H).allowed, p a = 1)
    (n : ℕ) (x : X) (F : A → O → ℝ)
    (hf : ∀ a ∈ (P.menu H).allowed, ∀ o,
      F a o ≤ P.relaxed n ((a,o)::H) (P.advance H a o x)) :
    (∑ a ∈ (P.menu H).allowed, p a * ∑ o, F a o) ≤ P.relaxed (n+1) H x := by
  rw [relaxed]
  refine (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
    (sum_le_sum (fun o _ => hf a ha o)) (hn a ha))).trans ?_
  exact (P.menu H).lottery _ hn ht

end Plant

/-! A table has one instruction at a merged internal memory state.
Paid coins, clocks and guard refusals are commands and receipts. -/
structure Table (A O M : Type*) where
  initial : M
  action : M → A
  update : M → O → M

namespace Table
variable {A O M : Type*} (C : Table A O M)

def expand : (n : ℕ) → M → Tree A O n
  | 0, _ => .stop
  | n+1, m => .issue (C.action m) (fun o => expand n (C.update m o))

def compile (n : ℕ) := C.expand n C.initial

theorem merged (n : ℕ) {m k : M} (h : m = k) : C.expand n m = C.expand n k := by rw [h]

end Table

namespace Plant
variable {A O X M : Type*} [Fintype O] (P : Plant A O X) (D : Menu (Table A O M))
  (n : ℕ) (H : History A O) (x : X)

def paid := D.best fun C => P.evaluate (C.compile n) H x

theorem sharp :
    IsGreatest {v | ∃ C ∈ D.allowed, P.evaluate (C.compile n) H x = v} (P.paid D n H x) := by
  obtain ⟨C,hC,h⟩ := D.attained fun C => P.evaluate (C.compile n) H x
  refine ⟨⟨C,hC,h.symm⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  exact D.available (fun C => P.evaluate (C.compile n) H x) hc

theorem upper (h : ∀ C ∈ D.allowed, P.legal (C.compile n) H) :
    P.paid D n H x ≤ P.relaxed n H x := D.upper fun C hC => P.domination (h C hC) x

theorem route (small : Menu (Table A O M)) (b : ℝ) :
    P.paid small n H x < b ∧ b ≤ P.paid D n H x ↔
      (∀ C ∈ small.allowed, P.evaluate (C.compile n) H x < b) ∧
      (∃ C ∈ D.allowed, b ≤ P.evaluate (C.compile n) H x) :=
  D.required small _ b

end Plant
end RenewableSelfRevision.Boundary
