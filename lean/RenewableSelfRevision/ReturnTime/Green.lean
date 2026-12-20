import RenewableSelfRevision.ReturnTime.Sums
noncomputable section
namespace RenewableSelfRevision.ReturnTime.Chain
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} (P : Chain S) (o : S)

/-- Expected visits before positive return to o and before jump n. -/
def visits : ℕ → Mass S
  | 0 => 0
  | n+1 => point o + skip o (send (visits n) P.K)

theorem increasing : Monotone (P.visits o) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => zero_le _
  | succ n ih =>
    rw [visits]
    conv_rhs => rw [visits]
    exact fun i => add_le_add_left (skip_mono o (send_mono P.K ih) i) (point o i)

theorem total_finite (n : ℕ) : ∑' i, P.visits o n i < ⊤ := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    simp only [visits,Pi.add_apply,ENNReal.tsum_add,point_mass,ENNReal.add_lt_top]
    exact ⟨ENNReal.one_lt_top,(ENNReal.tsum_le_tsum (fun i => skip_le _ _ i)).trans_lt
      (by rw [push_total];exact ih)⟩

theorem to_root (n : ℕ) : send (P.visits o n) P.K o ≤ 1 := by
  have hh := ENNReal.tsum_le_tsum (P.increasing o (Nat.le_succ n))
  rw [←push_total _ P,total _ o] at hh
  conv_rhs at hh => arg 1;ext i;rw [visits,Pi.add_apply]
  rw [ENNReal.tsum_add,point_mass] at hh
  have hu : ∑' i, skip o (send (P.visits o n) P.K) i < ⊤ :=
    (ENNReal.tsum_le_tsum (skip_le _ _)).trans_lt (by rw [push_total];exact P.total_finite o n)
  exact (ENNReal.add_le_add_iff_right hu.ne).mp hh

def green (i : S) := ⨆ n, P.visits o n i

theorem start : P.green o o = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n <;>simp [visits,point,skip]
  exact le_iSup_of_le 1 (by simp [visits,point,skip])

theorem excess [Countable S] : send (P.green o) P.K ≤ P.green o := by
  intro i
  unfold green
  rw [through P.K (P.increasing o)]
  apply iSup_le
  intro n
  by_cases he : i=o
  · subst i
    exact (P.to_root o n).trans_eq (P.start o).symm
  exact le_iSup_of_le (n+1) (by simp [visits,point,skip,he])

theorem present [Countable S] (i : S) : 0 < P.green o i := by
  induction P.links o i with
  | refl => rw [P.start];exact zero_lt_one
  | @tail x y _ hh ih =>
    exact lt_of_lt_of_le (ENNReal.mul_pos ih.ne' hh.ne')
      ((ENNReal.le_tsum (f:=fun i => P.green o i * P.K i y) x).trans (P.excess o y))

end RenewableSelfRevision.ReturnTime.Chain
