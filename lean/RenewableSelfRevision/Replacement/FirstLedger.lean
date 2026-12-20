import RenewableSelfRevision.HistoricalDynamics.Epoch
import RenewableSelfRevision.HistoricalDynamics.Selection

namespace RenewableSelfRevision.Replacement.FirstLedger
open HistoricalDynamics
variable {E I d : ℕ}

def replenish : ℕ × ℕ → ℕ → ℕ × ℕ
  | s,0 => s
  | s,n+1 => let z := replenish s n
             (min 10 (z.1+2),min 6 (z.2+1))

def alive (s : ℕ × ℕ) := 0 < s.1 ∧ 0 < s.2

def viable (E I d : ℕ) :=
  (∀ t ≤ d, alive (E-t,I-t)) ∧ ∀ n, alive (replenish (E-d-3,I-d) n)

theorem delay : viable E I d ↔ d+4 ≤ E ∧ d+1 ≤ I := by
  constructor
  · intro h
    have hu := h.2 0
    simp only [replenish,alive] at hu
    omega
  intro h
  constructor
  · intro t ht
    simp only [alive]
    omega
  intro n
  cases n with
  | zero => simp only [alive,replenish];omega
  | succ n => simp [alive,replenish]

theorem fixed : ¬∀ n : ℕ, alive (E-n,I-n) := by
  intro h
  simpa [alive] using h E

def yes (charge : Bool) : ℕ × ℕ :=
  (10-(if charge then 3 else 0),1)

def epoch (e : ℕ × ℕ) (charge : Bool) : ℕ × ℕ :=
  let u := replenish (e.1-(if charge then 3 else 0),e.2) 4
  (u.1,u.2-4)

theorem score (b : Bool) :
    (∀ n, alive (replenish (yes b) n)) ∧ epoch (10,1) b = (10,1) := by
  constructor
  · intro n
    cases n with
    | zero => cases b <;>simp [alive,replenish,yes]
    | succ n => simp [alive,replenish]
  cases b <;>decide

theorem words (l : List Bool) :
    l.foldl epoch (10,1) = (10,1) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,(score a).2,ih]

theorem one_bit (p : Bool → ℝ) (hp : p true+p false=1) :
    (p true/2 + p false/2) = 1/2 := by linarith

theorem repeated (p : ℕ → ℝ) (h : p 0 = 1)
    (hs : ∀ i, p (i+1) ≤ p i / 2) (n : ℕ) : p n ≤ (1/2:ℝ)^n := by
  have hh := iterated (r:=1/2) (p:=p) (by norm_num) (fun i => by linarith [hs i]) n
  simpa [h] using hh
end RenewableSelfRevision.Replacement.FirstLedger
