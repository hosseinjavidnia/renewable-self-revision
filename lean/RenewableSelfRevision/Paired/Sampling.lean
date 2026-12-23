import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card

/-! Exact conditional sampling for independent uniform offers. The offer is
recorded even when several distinct offers lead to the same successor. -/

noncomputable section
namespace RenewableSelfRevision.Paired.Sampling
open Finset
open scoped Classical

variable {S A : Type*} [Fintype A] (step : S → A → S) (ready : S → Prop)

def survives (s : S) : List A → Prop
  | [] => ready s
  | a :: w => ready s ∧ survives (step s a) w

private def prepend (p : Σ _ : A, List A) : List A := p.1 :: p.2

omit [Fintype A] in
private theorem prepend_injective : Function.Injective (prepend (A := A)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simpa [prepend] using h

/-- All surviving words of a prescribed length, with distinct first offers. -/
def live (s : S) : ℕ → Finset (List A)
  | 0 => if ready s then {[]} else ∅
  | n+1 => if ready s then
      (univ.sigma fun a => live (step s a) n).image prepend else ∅

theorem mem_live (s : S) (w : List A) (n : ℕ) :
    w ∈ live step ready s n ↔ w.length = n ∧ survives step ready s w := by
  induction n generalizing s w with
  | zero => cases w <;> by_cases hs : ready s <;> simp [live, survives, hs]
  | succ n ih =>
    cases w <;> by_cases hs : ready s <;>
      simp [live, survives, hs, mem_image, Sigma.exists, prepend, ih]

theorem live_succ (s : S) (hs : ready s) (n : ℕ) :
    (live step ready s (n+1)).card = ∑ a, (live step ready (step s a) n).card := by
  rw [live, if_pos hs, card_image_of_injective _ prepend_injective, card_sigma]

/-- Probability of remaining ready for the next n offers, computed backwards. -/
def backward (s : S) : ℕ → ℝ
  | 0 => if ready s then 1 else 0
  | n+1 => if ready s then
      (∑ a, backward (step s a) n) / Fintype.card A else 0

theorem backward_count (s : S) (n : ℕ) :
    backward step ready s n = (live step ready s n).card / (Fintype.card A : ℝ)^n := by
  induction n generalizing s with
  | zero => by_cases hs : ready s <;> simp [live, backward, hs]
  | succ n ih =>
    by_cases hs : ready s
    · rw [backward, if_pos hs, live_succ step ready s hs, Nat.cast_sum, pow_succ]
      simp_rw [ih]
      rw [← sum_div, div_div]
    · simp [backward, live, hs]

def choose (h : A → ℝ) (a : A) : ℝ := h a / ∑ b, h b

/-- A common positive rescaling of the stored backward probabilities cancels. -/
theorem rescale (h : A → ℝ) {c : ℝ} (hc : 0 < c) (a : A) :
    choose (fun b => h b / c) a = choose h a := by
  unfold choose
  rw [← sum_div, div_div_div_cancel_right₀ hc.ne']

/-- Product of the forward choice probabilities for a particular offer sequence. -/
def path (s : S) : List A → ℝ
  | [] => if ready s then 1 else 0
  | a :: w => if ready s then
      choose (fun b => backward step ready (step s b) w.length) a *
        path (step s a) w else 0

variable [Nonempty A]

theorem choice_count (s : S) (hs : ready s) (n : ℕ) (a : A) :
    choose (fun b => backward step ready (step s b) n) a =
      (live step ready (step s a) n).card / (live step ready s (n+1)).card := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [backward_count]
  rw [rescale _ (pow_pos hc n), live_succ step ready s hs, Nat.cast_sum]
  rfl

/-- The forward sampler cannot enter a dead branch. The denominator is positive
at every state from which a surviving continuation remains possible. -/
theorem valid_choices (s : S) (n : ℕ) (h : (live step ready s (n+1)).Nonempty) :
    let p := choose (fun b => backward step ready (step s b) n)
    (∑ a, p a) = 1 ∧ ∀ a, 0 ≤ p a ∧ (0 < p a ↔ (live step ready (step s a) n).Nonempty) := by
  have hs : ready s := by
    by_contra hn
    simp [live, hn] at h
  have ht : 0 < ((live step ready s (n+1)).card : ℝ) := by exact_mod_cast card_pos.mpr h
  dsimp only
  constructor
  · simp_rw [choice_count step ready s hs]
    rw [← sum_div, ← Nat.cast_sum, ← live_succ step ready s hs, div_self ht.ne']
  intro a
  rw [choice_count step ready s hs]
  refine ⟨div_nonneg (Nat.cast_nonneg _) ht.le, ?_⟩
  rw [lt_div_iff₀ ht, zero_mul, Nat.cast_pos, card_pos]

/-- Since all unconditioned words have equal mass, this is their conditional
law given survival. A failed prefix has zero mass, even if it admits no
surviving continuation. Only a surviving suffix needs a nonzero denominator. -/
theorem conditional_path (s : S) (w : List A) :
    path step ready s w = if survives step ready s w then
      1 / ((live step ready s w.length).card : ℝ) else 0 := by
  induction w generalizing s with
  | nil => by_cases hs : ready s <;> simp [path, live, survives, hs]
  | cons a w ih =>
    by_cases hs : ready s
    · rw [path, if_pos hs, choice_count step ready s hs, ih, survives, List.length_cons]
      by_cases hw : survives step ready (step s a) w
      · have hm := (mem_live step ready (step s a) w w.length).mpr ⟨rfl,hw⟩
        have hn : ((live step ready (step s a) w.length).card : ℝ) ≠ 0 := by
          exact_mod_cast (card_pos.mpr ⟨w,hm⟩).ne'
        rw [if_pos hw, if_pos ⟨hs,hw⟩, mul_comm, one_div, ← mul_div_assoc,
          inv_mul_cancel₀ hn]
      · simp [hw]
    · simp [path, survives, hs]

theorem normalized (s : S) (n : ℕ) (h : (live step ready s n).Nonempty) :
    ∑ w ∈ live step ready s n, path step ready s w = 1 := by
  have hcard : ((live step ready s n).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr h).ne'
  calc
    _ = ∑ _w ∈ live step ready s n, 1 / ((live step ready s n).card : ℝ) := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨hl,hs⟩ := (mem_live step ready s w n).mp hw
      rw [conditional_path, if_pos hs, hl]
    _ = 1 := by rw [sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard]

end RenewableSelfRevision.Paired.Sampling
