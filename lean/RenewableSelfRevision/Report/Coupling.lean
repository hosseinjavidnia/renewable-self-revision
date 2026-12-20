import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.Report
open Finset
open scoped Classical

variable {ι H : Type*} [Fintype ι]

def TV (p q : ι → ℝ) := (∑ i, |p i-q i|)/2

theorem conditional_tv (p q : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : ∀ i, 0 ≤ q i) (hp' : ∑ i,p i = a) (hq' : ∑ i,q i = b) :
    a * TV (fun i => p i/a) (fun i => q i/b) ≤
      ((∑ i, |p i-q i|)+|a-b|)/2 ∧ ((∑ i, |p i-q i|)+|a-b|)/2 ≤ ∑ i, |p i-q i| := by
  constructor
  · have hh (i : ι) : a*|p i/a-q i/b| ≤ |p i-q i|+q i*(|a-b|/b) := by
      rw [← abs_of_pos ha,← abs_mul]
      simp only [abs_of_pos ha]
      rw [show a*(p i/a-q i/b)=(p i-q i)+q i*(-(a-b)/b) by field_simp; ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_div,abs_neg,abs_of_pos hb,abs_of_nonneg (hq i)]
    have hi := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [← mul_sum,sum_add_distrib,← sum_mul,hq',mul_div_cancel₀ _ hb.ne'] at hi
    rw [TV,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi (by norm_num)
  · have hh := abs_sum_le_sum_abs (fun i => p i-q i) univ
    rw [sum_sub_distrib,hp',hq'] at hh
    linarith

theorem vanished (p q : ι → ℝ) {a : ℝ} (hp : ∑ i,p i = a) (hq : ∑ i,q i = 0) :
    a ≤ ∑ i, |p i-q i| := by
  have hh := abs_sum_le_sum_abs (fun i => p i-q i) univ
  rw [sum_sub_distrib,hp,hq,sub_zero] at hh
  exact (le_abs_self a).trans hh

structure Kernel (H ι : Type*) [Fintype ι] where
  row : H → ι → ℝ
  nn : ∀ h i, 0 ≤ row h i
  prob : ∀ h, ∑ i, row h i = 1

variable (shift : H → ι → H) (p q : Kernel H ι)

def expectation (f : H → ℝ) : ℕ → H → ℝ
  | 0, h => f h
  | n+1, h => ∑ i, p.row h i * expectation f n (shift h i)

theorem expectation_bounds {f : H → ℝ} (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) (n : ℕ) (h : H) :
    0 ≤ expectation shift p f n h ∧ expectation shift p f n h ≤ 1 := by
  induction n generalizing h with
  | zero => exact hf h
  | succ n ih =>
    rw [expectation]
    exact ⟨sum_nonneg fun i _ => mul_nonneg (p.nn h i) (ih _).1,
      (sum_le_sum fun i _ => mul_le_of_le_one_right (p.nn h i) (ih _).2).trans_eq (p.prob h)⟩

theorem step_bound (h : H) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |(∑ i, p.row h i*f i) - (∑ i, q.row h i*f i)| ≤ TV (p.row h) (q.row h) := by
  have he : (∑ i, p.row h i*f i) - (∑ i, q.row h i*f i) =
      ∑ i, (p.row h i-q.row h i)*(f i-1/2) := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,p.prob,q.prob]
    ring
  rw [he,TV,div_eq_mul_inv (∑ i, |p.row h i-q.row h i|),sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [(hf i).1],by linarith [(hf i).2]⟩) (abs_nonneg _)

def visits : ℕ → H → ℝ
  | 0, _ => 0
  | n+1, h => TV (p.row h) (q.row h) + ∑ i, p.row h i * visits n (shift h i)

theorem propagate {f : H → ℝ} (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) (n : ℕ) (h : H) :
    |expectation shift p f n h-expectation shift q f n h| ≤ visits shift p q n h := by
  induction n generalizing h with
  | zero => simp [visits,expectation]
  | succ n ih =>
    rw [visits,expectation,expectation,add_comm]
    let g i := expectation shift q f n (shift h i)
    refine (abs_sub_le _ (∑ i, p.row h i*g i) _).trans
      (add_le_add ?_ (step_bound p q h g (fun i => expectation_bounds shift q hf n _)))
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (p.nn _ _)]
    exact mul_le_mul_of_nonneg_left (ih _) (p.nn h i)

theorem propagate_fixed {f : H → ℝ} (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) (n : ℕ) (h : H)
    {δ : ℝ} (hd : ∀ g, TV (p.row g) (q.row g) ≤ δ) :
    |expectation shift p f n h-expectation shift q f n h| ≤ n*δ := by
  refine (propagate shift p q hf n h).trans ?_
  induction n generalizing h with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits,Nat.cast_succ,add_mul,one_mul,add_comm]
    have hh := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (ih (shift h i)) (p.nn h i))
    rw [← sum_mul,p.prob,one_mul] at hh
    exact add_le_add hh (hd h)

end RenewableSelfRevision.Report

