import RenewableSelfRevision.Markov.Excursions

/-!
# Finite stopped second moment

An elementary first-step recursion proves the maximal inequality directly
on the weighted finite history tree. No stochastic process extension is used.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law Finset
open scoped Classical InnerProductSpace

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) {M : S → A → E} {r K : ℝ}

theorem prob_nonneg (n : ℕ) (i : S) (P : List A → Prop) : 0 ≤ Q.probability n i P := by
  refine (Q.expect_const n i (0:ℝ)).symm.le.trans (Q.expect_mono (fun w _ => ?_))
  split_ifs <;> simp

theorem prob_le_one (n : ℕ) (i : S) (P : List A → Prop) : Q.probability n i P ≤ 1 := by
  refine le_trans (Q.expect_mono (fun w _ => ?_)) (Q.expect_const n i (1:ℝ)).le
  split_ifs <;> simp

def exitEvent (M : S → A → E) (i : S) (x : E) (r : ℝ) (w : List A) : Prop :=
  ∃ k, r ≤ ‖x + Q.partialSum M i w k‖

omit [InnerProductSpace ℝ E] in
theorem exit_cons {x : E} (hx : ‖x‖ < r) (i : S) (a : A) (w : List A) :
    exitEvent Q M i x r (a::w) ↔ exitEvent Q M (Q.dest i a) (x + M i a) r w := by
  constructor
  · rintro ⟨k|k,h⟩
    · simp [partialSum,accumulated,not_le.mpr hx] at h
    · exact ⟨k,by simpa [partialSum,accumulated,add_assoc] using h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by simpa [partialSum,accumulated,add_assoc] using h⟩

theorem exit_bound (hr : 0 ≤ r) (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (n : ℕ) (i : S) (x : E) :
    Q.probability n i (exitEvent Q M i x r) * r^2 ≤ ‖x‖^2 + n*K^2 := by
  induction n generalizing i x with
  | zero =>
    simp only [probability, expect_zero, Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h
    · obtain ⟨k,hk⟩ := h
      simp only [partialSum,List.take_nil,accumulated,add_zero] at hk
      rw [one_mul]
      exact pow_le_pow_left₀ hr hk 2
    · simp
  | succ n ih =>
    by_cases h : r ≤ ‖x‖
    · refine (mul_le_of_le_one_left (sq_nonneg _) (prob_le_one Q _ _ _)).trans ?_
      exact (pow_le_pow_left₀ hr h 2).trans (le_add_of_nonneg_right (by positivity))
    rw [probability,expect_succ,sum_mul]
    simp only [smul_eq_mul,mul_assoc]
    refine Q.affine_bound hm i x _ 2 (fun a => ?_)
    simp_rw [exit_cons Q (lt_of_not_ge h)]
    have hh := ih (Q.dest i a) (x + M i a)
    refine hh.trans ?_
    rw [norm_add_sq_real]
    push_cast
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hk i a) 2]

end RenewableSelfRevision.Order
