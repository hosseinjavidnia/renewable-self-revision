import RenewableSelfRevision.Supply.Entropy

/-! A direct posterior count estimate. The command law is untouched.
A counted segment is any finite family of positive labelled paths.
The path budget asks that replacing each successful offer row by
any subprobability row keeps the total segment mass at most one. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E W : Type*} [Fintype W] [Fintype E] {G : Graph S E}
  {p x : W → ℝ} {a : ℝ}

theorem finite_jensen (hp : ∀ w, 0 ≤ p w) (ha : ∑ w, p w = a) (hh : 0 < a)
    (hu : ∑ w, p w * exp (-x w) ≤ 1) :
    a * log a ≤ ∑ w, p w * x w := by
  have he (w : W) : p w * (log a + 1 - x w) ≤ a * (p w * exp (-x w)) := by
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (log a + -x w)) (hp w)
    rw [exp_add,exp_log hh] at hl
    linarith
  have ht := sum_le_sum (s:=univ) (fun w _ => he w)
  simp only [mul_sub,sum_sub_distrib,←sum_mul,ha,←mul_sum] at ht
  linarith [mul_le_mul_of_nonneg_left hu hh.le]

theorem conditioned [Fintype S] (G : Graph S E) (p : W → ℝ) (N : W → E → ℕ)
    (n a : ℝ) (x : E → ℝ)
    (hp : ∀ w, 0 < p w) (ha : ∑ w, p w = a) (hh : 0 < a)
    (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ e, ∑ w, p w * N w e = a*n*x e)
    (hu : ∀ q : E → ℝ, (∀ e, 0 ≤ q e) → (∀ i, G.out q i ≤ 1) →
      ∑ w, p w * ∏ e, (q e / G.p e)^(N w e) ≤ 1) :
    log a ≤ n * G.entropy x := by
  have hs (w : W) (e : E) (h : 0 < N w e) : 0 < G.prob x e := by
    rw [G.prob_pos x hx]
    have he : 0 < ∑ k, p k * (N k e:ℝ) :=
      sum_pos' (fun k _ => mul_nonneg (hp k).le (by positivity))
        ⟨w,mem_univ _,mul_pos (hp _) (by positivity)⟩
    rw [hc] at he
    exact (hx e).lt_of_ne (by intro h'; rw [←h',mul_zero] at he; exact lt_irrefl _ he)
  let f (w : W) := ∑ e, (N w e:ℝ)*G.score x e
  have he (w : W) : exp (-f w) = ∏ e, (G.prob x e / G.p e)^(N w e) := by
    unfold f
    rw [←sum_neg_distrib,exp_sum]
    refine prod_congr rfl fun e _ => ?_
    rcases (Nat.zero_le (N w e)).eq_or_lt with hz|hl
    · simp [←hz]
    rw [←mul_neg,exp_nat_mul,score,neg_sub,←log_div (hs w e hl).ne' (G.pos e).ne',
      exp_log (div_pos (hs w e hl) (G.pos e))]
  have hh' : ∑ w, p w * exp (-f w) ≤ 1 := by
    simp_rw [he]
    exact hu _ (G.prob_nn x hx) (G.substochastic x)
  apply le_of_mul_le_mul_left _ hh
  refine (finite_jensen (fun w => (hp w).le) ha hh hh').trans_eq ?_
  rw [entropy,←G.objective_eq x hx,objective]
  simp only [f,mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [←sum_mul,hc]

end RenewableSelfRevision.Supply
