import RenewableSelfRevision.Soft.Visit

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A)

theorem nonnegative (n : ℕ) (i : S) (f : List A → ℝ) (hf : ∀ w, 0 ≤ f w) :
    0 ≤ Q.expect n i f := by
  rw [← Q.expect_const n i (0:ℝ)]
  exact Q.expect_mono (fun w _ => hf w)

theorem detour (i j : S) (M N : ℕ) (hl : M ≤ N) (f : List A → ℝ) (hf : ∀ w, 0 ≤ f w)
    (v : ℝ) (hv : ∀ w : List A, w.length ≤ M → Q.last i w = j →
      v ≤ Q.expect (N-w.length) j (fun u => f (w++u))) :
    (1-miss Q j M i)*v ≤ Q.expect N i f := by
  induction M generalizing i N f with
  | zero =>
    rw [miss]
    split
    · next e =>
      subst i
      simpa using hv [] le_rfl rfl
    · simpa using nonnegative Q N i f hf
  | succ M ih =>
    rw [miss]
    split
    · next e =>
      subst i
      simpa using hv [] (by simp) rfl
    cases N with
    | zero => omega
    | succ N =>
      rw [expect_succ,← Q.const_avg 1 i,avg,avg,← sum_sub_distrib,sum_mul]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub,mul_assoc,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (Q.nn _ _)
      refine ih (Q.dest i a) N (by omega) (fun u => f (a::u)) (fun _ => hf _) ?_
      intro w hw he
      simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append] using
        hv (a::w) (Nat.succ_le_succ hw) he

end RenewableSelfRevision.Soft
