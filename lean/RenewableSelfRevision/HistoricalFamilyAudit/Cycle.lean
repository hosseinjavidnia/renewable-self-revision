import RenewableSelfRevision.HistoricalFamilyAudit.Survival

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Cycle

/-- At each substep in interval t, a site can stay occupied, be lost,
or be gained from its sole predecessor. There is no return into site 0. -/
structure Run (n : ℕ) where
  length : ℕ → ℕ
  on : ℕ → ℕ → ℕ → Prop
  step : ∀ t < n,∀ k < length t,∀ j < n,on t (k+1) j →
    on t k j ∨ (0 < j ∧ on t k (j-1))
  join : ∀ t < n,∀ j < n, on (t+1) 0 j → on t (length t) j

namespace Run
variable {n : ℕ} (p : Run n)

theorem stays (t : ℕ) (ht : t < n) (j : ℕ) (hj : j ≤ t)
    (clear : ∀ i < j,¬ p.on t 0 i) (k : ℕ) (hk : k ≤ p.length t) :
    ∀ i < j,¬ p.on t k i := by
  induction k with
  | zero => exact clear
  | succ k ih =>
    intro i hi h
    have hh := ih (by omega)
    rcases p.step t ht k hk i (by omega) h with h | ⟨hp,h⟩
    · exact hh i hi h
    · exact hh (i-1) (by omega) h

/-- Even arbitrary extra advances cannot restore a lost prefix.
Each prescribed site has one loss proposal in its own interval. -/
theorem emptied (loss : ∀ t < n, ∃ k < p.length t,¬ p.on t (k+1) t) :
    ∀ j < n,¬p.on n 0 j := by
  have inv (t : ℕ) (ht : t ≤ n) : ∀ j < t,¬p.on t 0 j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have clear := ih (by omega)
      have hs := p.stays t ht t le_rfl clear
      intro j hj h
      have hend := p.join t ht j (by omega) h
      by_cases hjt : j < t
      · exact hs _ le_rfl j hjt hend
      have he : j=t := by omega
      subst j
      obtain ⟨k,hk,hk'⟩ := loss t ht
      have hb (m : ℕ) (hm : k+1 ≤ m) (hm' : m ≤ p.length t) : ¬ p.on t m t := by
        induction m,hm using Nat.le_induction with
        | base => exact hk'
        | succ m hm hprev =>
          intro hon
          rcases p.step t ht m hm' t ht hon with h | ⟨hp,h⟩
          · exact hprev (by omega) h
          · exact hs m (by omega) (t-1) (by omega) h
      exact hb _ hk le_rfl hend
  exact inv n le_rfl
end Run

/-- Two starts with shared symmetric changes stay opposite. A common
first label disagrees with one of them. -/
theorem opposite (e : Bool → ℕ → Bool) (x : ℕ → Bool)
    (start : e true 0 = !(e false 0))
    (step : ∀ b j,e b (j+1) = xor (e b j) (x j)) (k : ℕ) (label : Bool) :
    ∃ b,e b k ≠ label := by
  have he (j : ℕ) : e true j = !(e false j) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [step,step,ih]
      cases e false j <;> cases x j <;> rfl
  by_cases h : e false k = label
  · exact ⟨true,by rw [he,h]; cases label <;> decide⟩
  exact ⟨false,h⟩

end RenewableSelfRevision.HistoricalFamilyAudit.Cycle
