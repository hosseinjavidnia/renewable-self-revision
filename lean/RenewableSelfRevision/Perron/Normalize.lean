import RenewableSelfRevision.Perron.Block
import RenewableSelfRevision.Markov.History
import Mathlib.Tactic.FieldSimp

/-! Perron normalisation, stationary dual functional and finite path weights. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Finset
variable {S A : Type*} [Fintype A] {P : Block S A}

def weight (P : Block S A) (i : S) : List A → ℝ
  | [] => 1
  | a :: w => P.p i a * P.weight (P.dest i a) w

namespace Eigen
variable (e : P.Eigen)

def q (i : S) (a : A) := P.p i a * e.v (P.dest i a) / (e.root * e.v i)

theorem q_nonneg (i : S) (a : A) : 0 ≤ e.q i a :=
  div_nonneg (mul_nonneg (P.nn _ _) (e.positive _).le) (mul_pos e.pos (e.positive _)).le

theorem q_pos (i : S) (a : A) : 0 < e.q i a ↔ 0 < P.p i a := by
  rw [q, div_pos_iff_of_pos_right (mul_pos e.pos (e.positive _)),
      mul_pos_iff_of_pos_right (e.positive _)]

theorem q_total (i : S) : ∑ a, e.q i a = 1 := by
  simp only [q, ← sum_div]
  exact (div_eq_one_iff_eq (mul_pos e.pos (e.positive i)).ne').mpr (e.row i)

def law : Markov.Law S A where
  dest := P.dest
  p := e.q
  nn := e.q_nonneg
  total := e.q_total
  reach := by
    intro i j
    simp_rw [e.q_pos]
    exact P.reach i j

theorem telescoping (i : S) (w : List A) :
    P.weight i w = e.root ^ w.length * e.v i / e.v (e.law.last i w) * e.law.weightPath i w := by
  induction w generalizing i with
  | nil => simp [weight, Markov.Law.weightPath, Markov.Law.last, (e.positive i).ne']
  | cons a w ih =>
    rw [weight, ih, Markov.Law.weightPath, Markov.Law.last, List.length_cons, pow_succ]
    change _ = _ / e.v (e.law.last (P.dest i a) w) * (e.q i a * e.law.weightPath (P.dest i a) w)
    rw [q]
    have h1 := e.pos
    have h2 := e.positive i
    have h3 := e.positive (P.dest i a)
    have h4 := e.positive (e.law.last (P.dest i a) w)
    field_simp

def ratio : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x i := x i / e.v i
  map_add' x y := by funext i; simp [add_div]
  map_smul' c x := by funext i; simp [mul_div_assoc]

theorem ratio_apply (x : S → ℝ) (i : S) : e.ratio x i = x i / e.v i := rfl

theorem conjugate (x : S → ℝ) :
    e.ratio (P.op x) = e.root • e.law.avg (e.ratio x) := by
  funext i
  rw [Pi.smul_apply, ratio_apply, op_apply, Markov.Law.avg, sum_div, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change _ = e.root * (e.q i a * e.ratio x (P.dest i a))
  rw [q, ratio_apply]
  have h1 := e.pos
  have h2 := e.positive i
  have h3 := e.positive (P.dest i a)
  field_simp

variable [Fintype S] (o : S)

def left : (S → ℝ) →ₗ[ℝ] ℝ := (e.law.mean o).comp e.ratio

theorem left_apply (x : S → ℝ) :
    e.left o x = ∑ i, e.law.weight o i / e.v i * x i := by
  rw [left, LinearMap.comp_apply, Markov.Law.mean_weight]
  refine sum_congr rfl fun i _ => ?_
  rw [ratio_apply]
  ring

theorem left_normalized : e.left o e.v = 1 := by
  rw [left, LinearMap.comp_apply]
  have hr : e.ratio e.v = fun _ => 1 :=
    funext fun i => div_self (e.positive i).ne'
  rw [hr, Markov.Law.mean_constant]

theorem left_positive {x : S → ℝ} (hx : 0 ≤ x) (i : S) (hi : 0 < x i) :
    0 < e.left o x :=
  e.law.mean_strict o (f := e.ratio x) (fun j => div_nonneg (hx j) (e.positive j).le)
    i (div_pos hi (e.positive i))

theorem left_op (x : S → ℝ) : e.left o (P.op x) = e.root * e.left o x := by
  rw [left, LinearMap.comp_apply, conjugate, map_smul, smul_eq_mul, Markov.Law.invariant]
  rfl

theorem left_mono {x y : S → ℝ} (h : x ≤ y) : e.left o x ≤ e.left o y := by
  rw [left_apply, left_apply]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    (div_pos (e.law.weight_pos o i) (e.positive i)).le

include o

theorem root_upper {x : S → ℝ} (hx : ∀ i, 0 < x i) {r : ℝ} (h : P.op x ≤ r • x) :
    e.root ≤ r := by
  have ht := e.left_mono o h
  rw [left_op, map_smul, smul_eq_mul] at ht
  exact (mul_le_mul_iff_left₀ (e.left_positive o (fun j => (hx j).le) o (hx o))).mp ht

theorem root_lower {x : S → ℝ} (hx : ∀ i, 0 < x i) {r : ℝ} (h : r • x ≤ P.op x) :
    r ≤ e.root := by
  have ht := e.left_mono o h
  rw [left_op, map_smul, smul_eq_mul] at ht
  exact (mul_le_mul_iff_left₀ (e.left_positive o (fun j => (hx j).le) o (hx o))).mp ht

theorem root_unique (f : P.Eigen) : e.root = f.root :=
  le_antisymm (e.root_upper o f.positive (fun i => (f.row i).le))
    (e.root_lower o f.positive (fun i => (f.row i).ge))

end Eigen
end RenewableSelfRevision.Perron.Block
