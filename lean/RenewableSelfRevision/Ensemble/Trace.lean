import RenewableSelfRevision.Ensemble.Queue

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

def record : List Flag → (List Queue.Event → S → ℝ) → S → ℝ
  | [],f => f []
  | a::w,f =>
    if a.1 then
      (T.K-T.J) *ᵥ record w (fun t => f ((a,false)::t)) +
      T.J *ᵥ record w (fun t => f ((a,true)::t))
    else b • record w (fun t => f ((a,false)::t))

omit [DecidableEq S] in
theorem record_mono (w : List Flag) {f g : List Queue.Event → S → ℝ}
    (h : ∀ t, t.map Prod.fst = w → f t ≤ g t) :
    T.record w f ≤ T.record w g := by
  induction w generalizing f g with
  | nil => exact h [] rfl
  | cons a w ih =>
    rw [record,record]
    split
    · exact add_le_add (monotone_vec T.sub (ih (fun t ht => h ((a,false)::t) (by simp [ht]))))
        (monotone_vec T.marked (ih (fun t ht => h ((a,true)::t) (by simp [ht]))))
    exact fun i => mul_le_mul_of_nonneg_left (ih (fun t ht =>
      h ((a,false)::t) (by simp [ht])) i) T.hb.le

omit [DecidableEq S] in
theorem calls_trace (f : ℕ → ℝ) (w : List Flag) (j : ℕ) :
    T.calls f w j = T.record w (fun t _ => f (j+Queue.changes t)) := by
  induction w generalizing j with
  | nil => simp [calls,record,Queue.changes]
  | cons a w ih =>
    rw [calls,record,ih,ih]
    split
    · rename_i h
      simp [h,Queue.changes,Queue.marked,add_assoc]
    simp [Queue.changes,Queue.marked]

def reused (M : ℕ) (s : List Bool) (n k : ℕ) :=
  avg u q n (fun w => if noMiss M s.length w then
    T.ν ⬝ᵥ T.record w (fun t _ => if k < Queue.paid M s t then 1 else 0) else 0)

omit [DecidableEq S] in
theorem reuse {M n m : ℕ} (s : List Bool) (h : s.length ≤ M)
    (hm : 0 < m) (hM : 2*m*M ≤ n) :
    T.funded M s.length n (n/m) ≤ T.reused M s n (n/(2*m)) := by
  apply avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le
  intro w _
  dsimp only
  split
  · rename_i he
    rw [T.calls_trace]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (T.init i)
    refine T.record_mono w ?_ i
    intro t ht j
    have hh := Queue.frequent s t h (by rwa [ht]) hm hM
    simp only [zero_add]
    split_ifs <;> first | omega | simp
  exact le_rfl

include T
omit [DecidableEq S] in
theorem next_start (M : ℕ) (hM : 0 < M) (h : ℕ) :
    1 ≤ after M h (false,true) ∧ after M h (false,true) ≤ M ∧
    flag u q (false,true) * b = (1-u)*q*b ∧ 0 < (1-u)*q*b := by
  exact ⟨by simp [after,refill,offer,take,show 1 ≤ M from hM],min_le_left ..,rfl,
    mul_pos (mul_pos (sub_pos.mpr T.hu.2) T.hq.1) T.hb⟩
end RenewableSelfRevision.Ensemble.Machine
