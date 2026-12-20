import RenewableSelfRevision.Missed.Rate
import RenewableSelfRevision.Soft.Visit
import RenewableSelfRevision.Soft.Physical

/-! A required operation can occur inside an event. A single positive
letter on which it is required suffices. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

variable (j : S) (e : A)

def avoids (i : S) : List A → Prop
  | [] => True
  | a::w => (i ≠ j ∨ a ≠ e) ∧ avoids (Q.dest i a) w

theorem avoids_le (n : ℕ) (i : S) :
    Q.probability (n+1) i (avoids Q j e i) ≤ 1 - Q.p j e + Q.p j e * miss Q j n i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = j
    · subst i
      rw [miss,if_pos rfl,mul_zero,add_zero,probability,expect_succ]
      simp_rw [expect_zero]
      have he : ∀ a, Q.p j a • (if avoids Q j e j [a] then (1:ℝ) else 0) =
          Q.p j a - if a = e then Q.p j e else 0 := by
        intro a
        by_cases h : a = e <;> simp [avoids,h]
      simp_rw [he,sum_sub_distrib,Q.total]
      simp
    rw [miss,if_neg h,mul_one,sub_add_cancel]
    exact Perron.probability_le_one _ _ _ _
  | succ n ih =>
    rw [miss]
    split
    · next h =>
      subst i
      rw [mul_zero,add_zero,probability,expect_succ]
      refine le_trans (b:=∑ a, (Q.p j a - if a = e then Q.p j e else 0)) ?_ ?_
      · refine sum_le_sum fun a _ => ?_
        by_cases h : a = e
        · simp [h,avoids,Law.expect_const]
        rw [if_neg h,sub_zero,smul_eq_mul]
        exact mul_le_of_le_one_right (Q.nn _ _)
          (Perron.probability_le_one Q (n+1) (Q.dest j a) (fun w => avoids Q j e j (a::w)))
      · simp [sum_sub_distrib,Q.total]
    · next h =>
      rw [probability,expect_succ]
      refine le_trans (b:=∑ a, Q.p i a * (1 - Q.p j e + Q.p j e * miss Q j n (Q.dest i a))) ?_ ?_
      · refine sum_le_sum fun a _ => ?_
        have hu := mul_le_mul_of_nonneg_left (ih (Q.dest i a)) (Q.nn i a)
        simpa [probability,avoids,h,smul_eq_mul] using hu
      · simp_rw [avg,mul_add,mul_left_comm (Q.p i _) (Q.p j e),sum_add_distrib,← sum_mul,
          ← mul_sum,Q.total,one_mul]; exact le_rfl

abbrev countRule (U : Offered S A X ℝ) :=
  pricedRule U (-(ContinuousLinearMap.id ℝ ℝ))

def counts (U : Offered S A X ℝ) :=
  ∀ i x a k y m d, U i x a k y m d → 0 ≤ m ∧
    (d = false → k = Q.dest i a ∧ (i = j → a = e → 1 ≤ m))

theorem frequency_test {U : Offered S A X ℝ} (hc : counts Q j e U)
    (hp : 0 ≤ p) (hp' : p < 1) :
    Test Q (countRule U) p 1 (max p (exp (-1))) (fun i _ => avoids Q j e i) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro i x a k y r d ⟨m,hm,rfl⟩
    have hl := (hc _ _ _ _ _ _ _ hm).1
    have hd : discount p d ∈ Set.Icc (0:ℝ) 1 := by cases d <;> simp [discount,hp,hp'.le]
    simp only [bill,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,one_mul]
    exact ⟨mul_nonneg hd.1 (exp_pos _).le,mul_le_one₀ hd.2 (exp_pos _).le (exp_le_one_iff.mpr (by linarith))⟩
  · rintro i x a k y r d ⟨m,hm,rfl⟩ ht
    obtain ⟨hl,hh⟩ := hc _ _ _ _ _ _ _ hm
    simp only [bill,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,one_mul] at ht
    cases d
    · obtain ⟨hu,hv⟩ := hh rfl
      refine ⟨hu,fun w hw => ⟨?_,by rw [← hu]; exact hw⟩⟩
      by_contra! h
      rw [discount,if_neg (by decide : false ≠ true),one_mul] at ht
      exact ht.not_ge ((exp_le_exp.mpr (neg_le_neg (hv h.1 h.2))).trans (le_max_right _ _))
    · exact (ht.not_ge ((mul_le_of_le_one_right hp
        (exp_le_one_iff.mpr (neg_nonpos.mpr hl))).trans (le_max_left _ _))).elim

end RenewableSelfRevision.Missed
