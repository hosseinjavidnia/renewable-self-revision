import RenewableSelfRevision.Markov.Payments

/-! The exact ordered-return test, including receipts that overflow a finite reserve. -/
namespace RenewableSelfRevision.Reserve

theorem finite_return_schedule {B s : ℝ} (hs : s ≤ B) (w : List ℝ) :
    funded B s w ↔
      (∀ a b, w = a ++ b → a.sum ≤ s) ∧
      (∀ a b c, w = a ++ b ++ c → b.sum ≤ B) := by
  have E := funded_iff (B := B) (sub_nonneg.mpr hs) w
  rw [sub_sub_cancel] at E
  rw [E]
  constructor
  · intro h
    constructor
    · intro a b hab
      have hh := ((run_le (sub_nonneg.mpr hs) a B).mp (h a b hab)).1
      linarith
    · intro a b c habc
      exact ((run_le (sub_nonneg.mpr hs) (a++b) B).mp (h (a++b) c habc)).2 a b rfl
  · rintro ⟨firstBound,segment⟩ a b e
    apply (run_le (sub_nonneg.mpr hs) a B).mpr
    constructor
    · linarith [firstBound a b e]
    · intro c d h
      exact segment c d b (by rw [← h,e])

theorem prefix_failure :
    (∀ a b, ([-1,1,1] : List ℝ) = a ++ b → a.sum ≤ 1) ∧
    ¬ funded 1 1 [-1,1,1] := by
  constructor
  · rintro (_|⟨x,(_|⟨y,(_|⟨z,(_|⟨v,l⟩)⟩)⟩)⟩) b e <;>
      simp_all <;> linarith
  · norm_num [funded, min_def]

end RenewableSelfRevision.Reserve
