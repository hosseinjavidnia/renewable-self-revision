import RenewableSelfRevision.Soft.Physical

noncomputable section
namespace RenewableSelfRevision.Soft
open Finset Markov Real
open scoped Classical
variable {S A X V I O : Type*} [Fintype A] [Fintype I] [Fintype O]
  (Q : Law S A) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (R : Offered S A X V) (b : ℝ) (u : S → ℝ) (t : V →L[ℝ] ℝ) (p : ℝ)

def untilt (i j : S) (m : V) := exp (b - t m + u i - u j)

omit [Fintype I] in
theorem weighted (s : Finset I) (f g : I → ℝ) (a r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (ht : ∑ i ∈ s, f i ≤ a) (hg : ∀ i ∈ s, 0 < f i → a*g i ≤ r) :
    ∑ i ∈ s, f i*g i ≤ r := by
  rcases ha.eq_or_lt with h|h
  · have hh (i : I) (hi : i ∈ s) : f i = 0 := le_antisymm
      ((single_le_sum hf hi).trans (ht.trans h.ge)) (hf _ hi)
    exact (sum_eq_zero (fun i hi => by rw [hh i hi,zero_mul])).trans_le hr
  · apply le_of_mul_le_mul_left _ h
    rw [mul_sum]
    refine le_trans (sum_le_sum (g:=fun i => f i*r) ?_) ?_
    · intro i hi
      rw [mul_left_comm]
      rcases (hf i hi).eq_or_lt with hz|hh
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (hg _ hi hh) hh.le
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ht hr

/-- At the changed prefix the undrawn reference remainder may be completed
independently. The normalized remainder has total at most p, while keeping
the letter has total at most one. A zero total needs no completion choice. -/
theorem mixture {i : S} {x : X} {z : V} {P : V → Prop} {n : ℕ}
    (hp : 0 ≤ p) (coin : A → I → ℝ) (change : A → I → Bool)
    (q : A → I → O → ℝ) (dest : A → I → O → S) (next : A → I → O → X)
    (mark : A → I → O → V) (w : A → I → O → ℝ)
    (hc : ∀ a l, 0 ≤ coin a l) (hc' : ∀ a, ∑ l, coin a l ≤ 1)
    (hq : ∀ a l k, 0 ≤ q a l k) (hq' : ∀ a l, ∑ k, q a l k ≤ discount p (change a l))
    (hr : ∀ a l k, 0 < Q.p i a → 0 < coin a l → 0 < q a l k →
      R i x a (dest a l k) (next a l k) (mark a l k) (change a l))
    (hw : ∀ a l k, 0 < Q.p i a → 0 < coin a l → 0 < q a l k →
      physical Q R b u t p P n (dest a l k) (next a l k) (z+mark a l k) (w a l k)) :
    physical Q R b u t p P (n+1) i x z
      (∑ a, Q.p i a * ∑ l, coin a l * ∑ k, q a l k *
        (untilt b u t i (dest a l k) (mark a l k) * w a l k)) := by
  rw [physical]
  intro y hy he
  refine sum_le_sum fun a _ => ?_
  rcases (Q.nn i a).eq_or_lt with hz|ha
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ ha.le
  refine weighted _ _ _ 1 _ (fun _ _ => hc _ _) zero_le_one (hy _) (hc' a) ?_
  intro l _ hl
  rw [one_mul]
  have hd : 0 ≤ discount p (change a l) := by unfold discount; split <;> simp [hp]
  refine weighted _ _ _ _ _ (fun _ _ => hq _ _ _) hd (hy _) (hq' a l) ?_
  intro k _ hk
  rw [← mul_assoc]
  exact he a _ _ _ _ _ (hr a l k ha hl hk) (hw a l k ha hl hk)

end RenewableSelfRevision.Soft
