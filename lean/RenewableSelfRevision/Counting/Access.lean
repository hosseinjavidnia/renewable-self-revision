import RenewableSelfRevision.Counting.Marked

/-! Reachability when every transition leading up to the desired
effect must itself respect service. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Renewal Finset
open scoped Classical
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}
open Renewal.Hit
variable {j : S → ℝ} {x : S}

theorem flux_path (hn : ∀ i y, 0 ≤ K i y) (hj : ∀ i, 0 ≤ j i) :
    (∃ n, 0 < flux K j n x) ↔ ∃ y, follows K x y ∧ 0 < j y := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => exact ⟨x,.refl,h⟩
    | succ n ih =>
      rw [flux] at h
      obtain ⟨z,hz,hz'⟩ := (weighted_pos (hn x) (flux_nonneg hn hj n)).mp h
      obtain ⟨y,e,he⟩ := ih hz'
      exact ⟨y,Relation.ReflTransGen.head hz e,he⟩
  · rintro ⟨y,e,h⟩
    induction e using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,h⟩
    | @head a b hab _ ih =>
      obtain ⟨n,hp⟩ := ih
      exact ⟨n+1,(weighted_pos (hn a) (flux_nonneg hn hj n)).mpr ⟨b,hab,hp⟩⟩

theorem hit_path (hn : ∀ i y, 0 ≤ K i y) (hj : ∀ i, 0 ≤ j i)
    (hs : ∀ i, j i + ∑ y, K i y ≤ 1) :
    0 < eventual K j x ↔ ∃ y, follows K x y ∧ 0 < j y := by
  rw [← flux_path hn hj]
  have h := flux_series hn hj hs x
  constructor
  · intro hp
    by_contra hb
    have hz (n) : flux K j n x = 0 :=
      ((flux_nonneg hn hj n x).eq_of_not_lt fun e => hb ⟨n,e⟩).symm
    rw [← h.tsum_eq] at hp
    simp [hz] at hp
  · rintro ⟨n,hp⟩
    rw [← h.tsum_eq]
    exact hp.trans_le (h.summable.le_tsum n (fun i _ => flux_nonneg hn hj i x))

def markedRow (T : S → S → ℝ) (i : S) := ∑ y, T i y

theorem actual_change {T : S → S → ℝ} (hn : ∀ i y, 0 ≤ K i y)
    (ht : ∀ i y, 0 ≤ T i y) (hs : ∀ i, ∑ y, (K i y + T i y) ≤ 1) :
    0 < eventual K (markedRow T) x ↔
      ∃ y, follows K x y ∧ ∃ z, 0 < T y z := by
  have hj : ∀ i, 0 ≤ markedRow T i := fun i => sum_nonneg fun y _ => ht i y
  have hs' (i) : markedRow T i + ∑ y, K i y ≤ 1 := by
    rw [markedRow, add_comm, ← sum_add_distrib]
    exact hs i
  rw [hit_path hn hj hs']
  apply exists_congr
  intro i
  refine and_congr_right (fun _ => ?_)
  simpa [markedRow] using weighted_pos (ht i) (fun _ => (zero_le_one : (0:ℝ) ≤ 1))

end RenewableSelfRevision.Counting
