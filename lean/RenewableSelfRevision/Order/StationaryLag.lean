import RenewableSelfRevision.Order.Lag
import RenewableSelfRevision.Markov.Moments

/-!
# Finite-history covariance under stationary starting weights

The double sums in the lag theorem are exactly the cross terms in the
stationary second moment of the original uncorrected histories.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law Finset Filter Topology
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (X Y : S → A → ℝ)

def pathMean (n : ℕ) (i : S) := Q.expect n i (Q.accumulated X i)

def pathCross (n : ℕ) (i : S) :=
  Q.expect n i (fun w => Q.accumulated X i w * Q.accumulated Y i w)

omit [Fintype S] in
theorem pathMean_sum (n : ℕ) :
    pathMean Q X n = ∑ k ∈ range n, Q.avg^[k] (Q.row X) := by
  induction n with
  | zero =>
    ext i
    simp [pathMean,expect_zero,accumulated]
  | succ n ih =>
    have he : pathMean Q X (n+1) = Q.row X + Q.avg (pathMean Q X n) := by
      funext i
      simp only [pathMean,expect_succ,accumulated,expect_add,Law.expect_const,smul_eq_mul,
        mul_add,sum_add_distrib,Pi.add_apply,avg,row]
    rw [he,ih,sum_range_succ',add_comm]
    congr 1
    funext j
    simp only [sum_apply,Function.iterate_succ_apply',avg,mul_sum]
    rw [sum_comm]

theorem pathMean_stationary (n : ℕ) :
    Q.mean o (pathMean Q X n) = n * Q.mean o (Q.row X) := by
  have hh (k : ℕ) : Q.mean o (Q.avg^[k] (Q.row X)) = Q.mean o (Q.row X) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Q.invariant,ih]
  simp only [pathMean_sum,map_sum,hh,sum_const,card_range,nsmul_eq_mul]

omit [Fintype S] in
theorem expect_product (n : ℕ) (i : S) (x y : ℝ) :
    Q.expect n i (fun w => (x + Q.accumulated X i w) * (y + Q.accumulated Y i w)) =
      x*y + x*pathMean Q Y n i + y*pathMean Q X n i + pathCross Q X Y n i := by
  have he (f : List A → ℝ) (r : ℝ) :
      Q.expect n i (fun w => r * f w) = r * Q.expect n i f := by
    simp only [Law.expect,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun w _ => by ring
  have h (a b : ℝ) : (x+a)*(y+b) = x*y + x*b + y*a + a*b := by ring
  simp only [h,expect_add,Law.expect_const,he,pathMean,pathCross]

theorem pathCross_succ (n : ℕ) :
    Q.mean o (pathCross Q X Y (n+1)) =
      cross Q o X Y + follow Q o X (pathMean Q Y n) + follow Q o Y (pathMean Q X n) +
      Q.mean o (pathCross Q X Y n) := by
  conv_rhs => rhs; rw [← Q.invariant o (pathCross Q X Y n)]
  unfold pathCross
  simp only [expect_succ,accumulated,expect_product]
  simp only [mean_weight,smul_eq_mul,
    cross,follow,LinearMap.coe_mk,AddHom.coe_mk,mul_add,sum_add_distrib,avg]
  rfl

theorem pathCross_sum (n : ℕ) :
    Q.mean o (pathCross Q X Y n) =
      n * cross Q o X Y +
      (∑ m ∈ range n, ∑ k ∈ range m, lag Q o X Y k) +
      (∑ m ∈ range n, ∑ k ∈ range m, lag Q o Y X k) := by
  induction n with
  | zero => simp [pathCross,expect_zero,accumulated,mean_weight]
  | succ n ih =>
    rw [pathCross_succ,ih,sum_range_succ,sum_range_succ]
    simp only [pathMean_sum,map_sum,lag]
    push_cast
    ring

theorem pathCross_limit (hx : Q.center o (Q.row X) = 0)
    (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun n : ℕ => Q.mean o (pathCross Q X Y n) / (n:ℝ))
      atTop (𝓝 (cross Q o (Q.correct o X) (Q.correct o Y))) := by
  apply (covariance_cesaro Q o X Y hx hy).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [pathCross_sum,add_div,add_div,mul_div_cancel_left₀ _ (by positivity)]

end RenewableSelfRevision.Order
