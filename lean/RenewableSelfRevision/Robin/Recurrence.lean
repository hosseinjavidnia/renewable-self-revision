import RenewableSelfRevision.RobinPass.Walk

noncomputable section
namespace RenewableSelfRevision.Robin
open Markov Markov.Law RobinPass Real Set Finset
open scoped Classical

def massAt (b N : ℝ) (n : ℕ) (x : ℝ) :=
  Q.expect n () (fun w => if Reserve.safe N (N*x) (w.map (Y ())) then
    exp (b * (Q.accumulated Y () w) / N) else 0)

theorem massAt_init (b N : ℝ) (n : ℕ) : massAt b N n 0 = mass b N n := by
  simp [massAt,mass]

theorem massAt_fail {N x : ℝ} (hN : 0 < N) (hx : 1 < x) (b : ℝ) (n : ℕ) :
    massAt b N n x = 0 := by
  have hn (w : List ℝ) : ¬Reserve.safe N (N*x) w :=
    fun h => (lt_mul_of_one_lt_right hN hx).not_ge (h [] w rfl)
  simp [massAt,hn,Law.expect]

theorem massAt_zero {N x : ℝ} (hN : 0 < N) (hx : x ≤ 1) (b : ℝ) :
    massAt b N 0 x = 1 := by
  have h : Reserve.safe N (N*x) [] := by
    intro u v e
    rw [(List.nil_eq_append_iff.mp e).1,Reserve.run]
    exact mul_le_of_le_one_right hN.le hx
  simp [massAt,expect_zero,h,accumulated]

theorem massAt_succ {N x : ℝ} (hN : 0 < N) (hx : x ≤ 1) (b : ℝ) (n : ℕ) :
    massAt b N (n+1) x =
    (exp (b/N)*massAt b N n (max 0 (x+1/N)) + exp (-b/N)*massAt b N n (max 0 (x-1/N)))/2 := by
  have step (a : Bool) :
      Q.expect n (Q.dest () a) (fun w => if Reserve.safe N (N*x) ((a::w).map (Y ())) then
        exp (b * (Q.accumulated Y () (a::w)) / N) else 0) =
      exp (b * Y () a / N) * massAt b N n (max 0 (x + Y () a/N)) := by
    have e : N * max 0 (x + Y () a / N) = max 0 (N*x+Y () a) := by
      rw [mul_max_of_nonneg _ _ hN.le,mul_zero,mul_add,mul_div_cancel₀ _ hN.ne']
    have hd : Q.dest () a = () := rfl
    unfold massAt Law.expect
    rw [hd,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [List.map_cons,Reserve.safe_cons,mul_le_of_le_one_right hN.le hx,true_and,
      accumulated,hd,e,smul_eq_mul]
    split
    · rw [mul_add,add_div,exp_add]
      ring
    · ring
  conv_lhs => unfold massAt
  rw [expect_succ]
  simp only [Fintype.sum_bool, step, smul_eq_mul]
  change 1/2 * (exp (b * 1 / N) * massAt b N n (max 0 (x+1/N))) +
    1/2 * (exp (b * -1 / N) * massAt b N n (max 0 (x+ -1/N))) = _
  rw [mul_one,mul_neg_one,show -1/N = -(1/N) by ring,← sub_eq_add_neg]
  ring

end RenewableSelfRevision.Robin
