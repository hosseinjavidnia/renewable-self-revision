import RenewableSelfRevision.Placement.Cell

/- Adapted from RenewableSelfRevision.Triangle.Words for the fair binary stream. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card

noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Finset
open scoped Classical

def prepend (x : Act × List Act) := x.1 :: x.2

theorem prepend_injective : Function.Injective prepend := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simpa [prepend] using h

/-- The uniform sample space before any failures are removed. -/
def words : ℕ → Finset (List Act)
  | 0 => {[]}
  | n+1 => (alphabet ×ˢ words n).image prepend

@[simp] theorem word_mem (w : List Act) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w <;> simp [words, mem_image, Prod.exists, prepend, ih,alphabet]

theorem words_card (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, card_image_of_injective _ prepend_injective, card_product, ih,
        show alphabet.card = 2 by decide, pow_succ']

def live (b : ℕ) (s : State) (n : ℕ) := (words n).filter (survives b s)

@[simp] theorem live_mem (b : ℕ) (s : State) (n : ℕ) (w : List Act) :
    w ∈ live b s n ↔ w.length = n ∧ survives b s w := by simp [live]

def clean (b n : ℕ) := (live b full n).filter (fun w => lost full w = 0)

def band (b : ℕ) (n : ℕ) (width : ℝ) :=
  (live b full n).filter (fun w => |(use w : ℝ)| ≤ width)

def volume (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) (n : ℕ) : ℝ :=
  ∑ w ∈ live b s n, q ^ lost s w * g (finish s w)

theorem volume_zero {b : ℕ} {s : State} (h : Valid b s) (q : ℝ) (g : State → ℝ) :
    volume b q g s 0 = g s := by simp [volume, live, words, sum_filter, survives, h, lost, finish]

theorem volume_succ {b : ℕ} {s : State} (h : Valid b s) (q : ℝ) (g : State → ℝ) (n : ℕ) :
    volume b q g s (n+1) = 2 * kernel b q (fun t => volume b q g t n) s := by
  unfold volume live
  rw [sum_filter, words, sum_image prepend_injective.injOn, sum_product]
  unfold kernel
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_congr rfl fun a _ => ?_
  unfold single
  by_cases hs : Valid b (step s a)
  · simp only [if_pos hs, sum_filter, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp [prepend, survives, h, lost, finish, pow_add, mul_assoc]
  · rw [if_neg hs]
    refine sum_eq_zero fun w _ => ?_
    have ht : ¬ survives b (step s a) w := by cases w <;> simp [survives, hs]
    simp [prepend, survives, ht]

theorem volume_exact {b : ℕ} {q r : ℝ} {g : State → ℝ}
    (ev : ∀ s, Valid b s → kernel b q g s = r * g s)
    (n : ℕ) (s : State) (hs : Valid b s) : volume b q g s n = (2*r)^n * g s := by
  induction n generalizing s with
  | zero => simp [volume_zero hs]
  | succ n ih =>
    rw [volume_succ hs, pow_succ]
    have eq : kernel b q (fun t => volume b q g t n) s = (2*r)^n * kernel b q g s := by
      unfold kernel
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      unfold single
      split_ifs with ha
      · simp only [ih _ ha]; ring
      · simp
    rw [eq,ev s hs]
    ring

theorem volume_upper {b : ℕ} {q r : ℝ} {g : State → ℝ} (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ev : ∀ s, Valid b s → kernel b q g s ≤ r * g s)
    (n : ℕ) (s : State) (hs : Valid b s) : volume b q g s n ≤ (2*r)^n * g s := by
  induction n generalizing s with
  | zero => simp [volume_zero hs]
  | succ n ih =>
    rw [volume_succ hs, pow_succ]
    have bd : kernel b q (fun t => volume b q g t n) s ≤ (2*r)^n * kernel b q g s := by
      unfold kernel
      rw [← mul_div_assoc, mul_sum]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine sum_le_sum fun a _ => ?_
      unfold single
      split_ifs with ha
      · rw [mul_left_comm ((2*r)^n)]
        exact mul_le_mul_of_nonneg_left (ih _ ha) (pow_nonneg hq _)
      · simp
    calc
      _ ≤ 2 * ((2*r)^n * (r*g s)) :=
        mul_le_mul_of_nonneg_left
          (bd.trans (mul_le_mul_of_nonneg_left (ev s hs) (by positivity))) (by norm_num)
      _ = _ := by ring

end RenewableSelfRevision.Placement.Line
