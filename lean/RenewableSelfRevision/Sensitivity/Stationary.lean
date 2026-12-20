import RenewableSelfRevision.Sensitivity.Innovation
import RenewableSelfRevision.Markov.Drift

/-! Exact stationary finite-horizon expectations and orthogonality. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S]
  (J W : S → A → ℝ) (o : S) (Q : Law S A)

def expectation (n : ℕ) : (S → List A → ℝ) →ₗ[ℝ] ℝ where
  toFun F := Q.mean o fun i => Q.expect n i (F i)
  map_add' F G := by
    simp only [Pi.add_apply,Law.expect,smul_eq_mul,mul_add,sum_add_distrib]
    exact map_add (Q.mean o) (fun i => Q.expect n i (F i)) (fun i => Q.expect n i (G i))
  map_smul' c F := by
    simp only [Pi.smul_apply,Law.expect,smul_eq_mul,mul_left_comm _ c,←mul_sum]
    exact map_smul (Q.mean o) c (fun i => Q.expect n i (F i))

theorem expectation_const (n : ℕ) (c : ℝ) : expectation o Q n (fun _ _ => c) = c := by
  simp [expectation,Law.expect_const,Q.mean_constant]

theorem expectation_mono (n : ℕ) {F G : S → List A → ℝ}
    (h : ∀ i w, List.length w = n → F i w ≤ G i w) :
    expectation o Q n F ≤ expectation o Q n G := by
  simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Q.mean_weight,Q.mean_weight]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Q.expect_mono (h i)) (Q.weight_pos o i).le

theorem stationary_sum (n : ℕ) :
    expectation o Q n (Q.accumulated J) = n * mean J o Q := by
  induction n with
  | zero => simp [expectation,expect_zero,accumulated,Q.mean_constant]
  | succ n ih =>
    let f (i : S) := Q.expect n i (Q.accumulated J i)
    have he (i : S) :
        Q.expect (n+1) i (Q.accumulated J i) = Q.row J i + Q.avg f i := by
      rw [Q.expect_succ]
      simp only [accumulated,Q.expect_add,Q.expect_const,smul_eq_mul,mul_add,sum_add_distrib]
      rfl
    change Q.mean o (fun i => Q.expect (n+1) i (Q.accumulated J i)) = _
    rw [show (fun i => Q.expect (n+1) i (Q.accumulated J i)) = Q.row J + Q.avg f from funext he,
      map_add,Q.invariant]
    change Q.mean o f = _ at ih
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_comm]
    rfl

omit [Fintype S] in
theorem zero_walk {D : S → A → ℝ} (hd : Q.row D = 0) (n : ℕ) (i : S) :
    Q.expect n i (Q.accumulated D i) = 0 := by
  induction n generalizing i with
  | zero => simp [expect_zero,accumulated]
  | succ n ih =>
    rw [Q.expect_succ]
    simp only [accumulated,Q.expect_add,Q.expect_const,ih,add_zero]
    exact congrFun hd i

omit [Fintype S] in
theorem cross_step {D E : S → A → ℝ} (hd : Q.row D = 0) (he : Q.row E = 0)
    (n : ℕ) (i : S) :
    Q.expect (n+1) i (fun w => Q.accumulated D i w * Q.accumulated E i w) =
      Q.row (fun x a => D x a * E x a) i +
      Q.avg (fun x => Q.expect n x (fun w => Q.accumulated D x w * Q.accumulated E x w)) i := by
  rw [Q.expect_succ,row,avg,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  let j := Q.dest i a
  let d := D i a
  let e := E i a
  have hh : Q.expect n j (fun w => (d + Q.accumulated D j w) * (e + Q.accumulated E j w)) =
      d*e + Q.expect n j (fun w => Q.accumulated D j w * Q.accumulated E j w) := by
    simp only [add_mul,mul_add,Q.expect_add,Q.expect_const]
    have h1 : Q.expect n j (fun w => d * Q.accumulated E j w) = 0 := by
      have h := zero_walk Q he n j
      simp only [Law.expect,smul_eq_mul,mul_left_comm _ d,← mul_sum]
      rw [show (∑ w ∈ histories A n, Q.weightPath j w * Q.accumulated E j w) = 0 from h,mul_zero]
    have h2 : Q.expect n j (fun w => Q.accumulated D j w * e) = 0 := by
      have h := zero_walk Q hd n j
      simp only [Law.expect,smul_eq_mul,←mul_assoc,← sum_mul]
      rw [show (∑ w ∈ histories A n, Q.weightPath j w * Q.accumulated D j w) = 0 from h,zero_mul]
    rw [h1,h2,add_zero,zero_add]
  simp only [accumulated,smul_eq_mul,←mul_add]
  exact congrArg (Q.p i a * ·) hh

theorem cross_exact (n : ℕ) :
    expectation o Q n (fun i w => Q.accumulated (innovation J o Q) i w *
      Q.accumulated (innovation W o Q) i w) = n * covariance J W o Q := by
  let D := innovation J o Q
  let E := innovation W o Q
  let f (n : ℕ) (i : S) := Q.expect n i (fun w => Q.accumulated D i w * Q.accumulated E i w)
  change Q.mean o (f n) = _
  induction n with
  | zero => simp [f,expect_zero,accumulated,Q.mean_constant]
  | succ n ih =>
    have he : f (n+1) = Q.row (fun x a => D x a * E x a) + Q.avg (f n) :=
      funext (cross_step Q (innovation_row J o Q) (innovation_row W o Q) n)
    rw [he,map_add,Q.invariant,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
    rfl

end RenewableSelfRevision.Sensitivity
