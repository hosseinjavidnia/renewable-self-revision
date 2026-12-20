import RenewableSelfRevision.Leak.Cut
import RenewableSelfRevision.RobinPass.Walk

/-! The guard is checked after every complete stroke. Starting from x,
the available stock just before the transaction is (B−Bx)(1−ℓ/B²). -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Markov RobinPass Filter Topology
open scoped Classical

def stroke (ℓ B x : ℝ) (u : Bool) :=
  max 0 (x + Y () u/B + ℓ*(1-x)/B^2)

def finish (ℓ B : ℝ) (x : ℝ) (w : List Bool) := w.foldl (stroke ℓ B) x

def Safe (ℓ a B : ℝ) : ℝ → List Bool → Prop
  | x, [] => x ≤ a
  | x, u::w => x ≤ a ∧ Safe ℓ a B (stroke ℓ B x u) w

def test (ℓ a B δ : ℝ) (i : Unit) (w : List Bool) :=
  Safe ℓ a B 0 w ∧ -(δ*w.length/B) ≤ Q.accumulated Y i w

def gammaSup (ℓ a B δ : ℝ) := Upper.timeSup Q.weightPath (test ℓ a) () B δ
def gammaInf (ℓ a B δ : ℝ) := Upper.timeInf Q.weightPath (test ℓ a) () B δ

variable {ℓ a B x δ : ℝ} {w : List Bool} {u : Bool}

theorem weight (w : List Bool) : Q.weightPath () w = (1/2:ℝ)^w.length := by
  induction w with
  | nil => simp [Law.weightPath]
  | cons u w ih =>
    rw [Law.weightPath,List.length_cons,pow_succ',← ih]
    rfl

theorem changes (w : List Bool) :
    Q.accumulated Y () w = 2*(w.count true:ℝ) - w.length := by
  rw [sum_eq]
  induction w with
  | nil => simp
  | cons u w ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases u <;> simp [Y] <;> ring

theorem stroke_nn : 0 ≤ stroke ℓ B x u := le_max_left _ _

theorem stock (hB : 0 < B) (ℓ x : ℝ) (u : Bool) :
    B - B*stroke ℓ B x u = min B ((B-B*x)*(1-ℓ/B^2)-Y () u) := by
  have he : (B-B*x)*(1-ℓ/B^2)-Y () u = B-B*(x + Y () u/B + ℓ*(1-x)/B^2) := by
    field_simp
    ring
  rw [he,stroke,mul_max_of_nonneg _ _ hB.le,mul_zero,max_def,min_def]
  split_ifs <;> linarith

theorem Safe.start (h : Safe ℓ a B x w) : x ≤ a := by
  cases w with
  | nil => exact h
  | cons _ _ => exact h.1

theorem Safe.paid (h : Safe ℓ a B x (u::w)) (hB : 0 < B) (ha : a ≤ 1) :
    Y () u ≤ (B-B*x)*(1-ℓ/B^2) := by
  have he := h.2.start.trans ha
  have hu : 0 ≤ B - B*stroke ℓ B x u := sub_nonneg.mpr (mul_le_of_le_one_right hB.le he)
  rw [stock hB] at hu
  exact sub_nonneg.mp (le_min_iff.mp hu).2

theorem finish_nil (ℓ B x : ℝ) : finish ℓ B x [] = x := rfl
theorem finish_cons (ℓ B x : ℝ) (u : Bool) (w : List Bool) :
    finish ℓ B x (u::w) = finish ℓ B (stroke ℓ B x u) w := rfl

theorem Safe.last (h : Safe ℓ a B x w) : finish ℓ B x w ≤ a := by
  induction w generalizing x with
  | nil => exact h.start
  | cons _ _ ih => exact ih h.2

theorem Safe.append (x : ℝ) (u v : List Bool) : Safe ℓ a B x (u++v) ↔
    Safe ℓ a B x u ∧ Safe ℓ a B (finish ℓ B x u) v := by
  induction u generalizing x with
  | nil => exact ⟨fun h => ⟨h.start,h⟩,fun h => h.2⟩
  | cons j u ih => rw [List.cons_append,Safe,Safe,ih,finish_cons,and_assoc]

theorem threshold (hB : 0 < B) (w : List Bool) :
    -(δ*w.length/B) ≤ Q.accumulated Y () w ↔
    (1/2-δ/(2*B))*w.length ≤ (w.count true:ℝ) := by
  rw [changes]
  field_simp
  constructor <;> intro h <;> linarith

end RenewableSelfRevision.Leak
