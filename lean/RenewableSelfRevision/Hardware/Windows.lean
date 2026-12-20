import RenewableSelfRevision.Hardware.Decision

open Finset
noncomputable section
namespace RenewableSelfRevision.Hardware.Decision

variable {S A : Type*} [Fintype S] (D B : Decision S A)

-- The final decision is at the report. Allocation precedes that report.
def cycle : ℕ → Decision S A
  | 0 => D
  | 1 => B
  | n+2 => cycle n

def close (v : S → ℝ) := B.truthful (D.truthful v)
def run : ℕ → S → ℝ
  | 0 => 1
  | n+1 => close D B (run n)

theorem alternating (n : ℕ) :
    reference (cycle D B) 1 (2*n) = run D B n ∧
    reference (cycle D B) 1 (2*n+1) = D.truthful (run D B n) ∧
    cycle D B (2*n) = D ∧ cycle D B (2*n+1) = B := by
  induction n with
  | zero => simp [reference,run,cycle]
  | succ n ih =>
    obtain ⟨_,h₂,h₃,h₄⟩ := ih
    rw [Nat.mul_succ]
    have h : cycle D B (2*n+2) = D := h₃
    have h' : cycle D B (2*n+2+1) = B := h₄
    have hz : reference (cycle D B) 1 (2*n+2) = run D B (n+1) := by
      rw [show 2*n+2 = 2*n+1+1 by omega,reference,h₂,h₄];rfl
    exact ⟨hz,by rw [reference,h,hz],h,h'⟩

/-- Ratio of largest to smallest truthful continuation over the installed class. -/
def span (R : ℝ) (v : S → ℝ) :=
  ∃ l : ℝ, 0 < l ∧ (∀ s, l ≤ v s) ∧ (∀ s, v s ≤ R*l)

variable {v w : S → ℝ} {R l : ℝ}

theorem scaled {s : S} {a : A} (h : ∀ x, l * v x ≤ w x) :
    l * D.leaf v s a ≤ D.leaf w s a := by
  rw [leaf,leaf, mul_sum]
  exact sum_le_sum fun x _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h x) (D.nn ..)

theorem scaled' {s : S} {a : A} (h : ∀ x, w x ≤ l * v x) :
    D.leaf w s a ≤ l * D.leaf v s a := by
  rw [leaf,leaf, mul_sum]
  exact sum_le_sum fun x _ => by rw [mul_left_comm l]; exact mul_le_mul_of_nonneg_left (h x) (D.nn ..)

theorem carried (h : span R v) : ∃ l : ℝ, 0 < l ∧
    (∀ s, l * D.truthful 1 s ≤ D.truthful v s) ∧
    (∀ s, D.truthful v s ≤ (R*l) * D.truthful 1 s) := by
  obtain ⟨l,hl,hlo,hhi⟩ := h
  exact ⟨l,hl, fun _ => D.scaled (by simpa using hlo),fun _ => D.scaled' (by simpa using hhi)⟩

theorem robust (h : ∃ l : ℝ, 0 < l ∧ (∀ s, l * w s ≤ v s) ∧
    (∀ s, v s ≤ (R*l) * w s))
    {s : S} {a : A} (hgap : R * D.leaf w s a < D.truthful w s) :
    D.leaf v s a < D.truthful v s := by
  obtain ⟨l,hl,hlo,hhi⟩ := h
  refine lt_of_le_of_lt (D.scaled' hhi) (lt_of_lt_of_le ?_ (D.scaled hlo))
  rw [mul_comm R, mul_assoc]
  exact mul_lt_mul_of_pos_left hgap hl

theorem robust_leaf (h : span R v) {s : S} {a : A}
    (hgap : R * D.leaf 1 s a < D.truthful 1 s) : D.leaf v s a < D.truthful v s := by
  apply D.robust _ hgap
  simpa [span] using h

theorem simple [Fintype A] (K : ∀ n, (cycle D B n).Alter)
    (hr : 1 ≤ R)
    (renew : ∀ n, span R (run D B n) → span R (run D B (n+1)))
    (terminal : ∀ v, span R v → D.strict v)
    (first : ∀ s a, a ≠ B.choice s →
      R * B.leaf (D.truthful 1) s a < B.truthful (D.truthful 1) s)
    (n : ℕ) :
    attacked (cycle D B) K 1 (2*n) ≤ run D B n ∧
    ∀ s, changed (cycle D B) K (2*n) s → attacked (cycle D B) K 1 (2*n) s < run D B n s := by
  have hh (m : ℕ) : span R (run D B m) := by
    induction m with
    | zero => exact ⟨1,one_pos,fun _ => le_rfl,fun _ => by simpa [run] using hr⟩
    | succ m ih => exact renew m ih
  rw [← (alternating D B n).1]
  apply feedback _ _ zero_le_one
  intro m _
  let j := m/2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := alternating D B j
  rcases show m = 2*j ∨ m = 2*j+1 by unfold j;omega with e|e
  · rw [e,h₁,h₃]
    exact terminal _ (hh j)
  rw [e,h₂,h₄]
  exact fun s a h => B.robust (D.carried (hh j)) (first s a h)

theorem equal_return {r : ℝ} (h : 0 < r)
    (he : ∀ s, close D B 1 s = r) (n : ℕ) :
    run D B n = (fun _ => r^n) ∧ span 1 (run D B n) := by
  suffices hh : run D B n = fun _ => r^n by
    rw [hh]
    exact ⟨rfl,r^n,pow_pos h _, fun _ => le_rfl,fun _ => (one_mul _).symm.le⟩
  induction n with
  | zero => ext;simp [run]
  | succ n ih =>
    ext s
    rw [run,ih,pow_succ,← he s]
    simp only [close,truthful,leaf,Pi.one_apply,mul_one, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end RenewableSelfRevision.Hardware.Decision

