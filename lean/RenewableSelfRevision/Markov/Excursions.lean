import RenewableSelfRevision.Markov.Drift

/-! Explicit bounds on every subinterval without independence from marks or
other stores. Rows corresponding to zero probability remain in the sums. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Real
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) {Y : S → A → ℝ}

def probability (n : ℕ) (i : S) (P : List A → Prop) :=
  Q.expect n i (fun v => if P v then (1:ℝ) else 0)

theorem probability_mono {n : ℕ} {i : S} {P R : List A → Prop}
    (h : ∀ v, v.length = n → P v → R v) : Q.probability n i P ≤ Q.probability n i R := by
  refine Q.expect_mono fun v hv => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (h v hv h1)).elim
  · exact zero_le_one
  · exact le_rfl

theorem probability_union (n : ℕ) (i : S) (P R : List A → Prop) :
    Q.probability n i (fun v => P v ∨ R v) ≤ Q.probability n i P + Q.probability n i R := by
  unfold probability
  rw [← expect_add]
  refine Q.expect_mono fun v _ => ?_
  by_cases hp : P v <;> by_cases hr : R v <;> norm_num [hp,hr]

theorem probability_finite {ι : Type*} (D : Finset ι) (n : ℕ) (i : S)
    (P : ι → List A → Prop) :
    Q.probability n i (fun v => ∃ j ∈ D, P j v) ≤ ∑ j ∈ D, Q.probability n i (P j) := by
  induction D using Finset.induction_on with
  | empty => simp [probability,expect_const]
  | @insert j D hj ih =>
    rw [sum_insert hj]
    simp only [exists_mem_insert]
    exact (Q.probability_union n i _ _).trans (add_le_add le_rfl ih)

theorem tail (n : ℕ) (i : S) {s C : ℝ} (hs : 0 < s) (R : ℝ)
    (h : Q.expect n i (fun v => exp (s*Q.accumulated Y i v)) ≤ C) :
    Q.probability n i (fun v => R < Q.accumulated Y i v) ≤ C * exp (-s*R) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  unfold probability expect
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Q.weightPath_nn i v)
  split_ifs with hh
  · rw [← exp_add]
    exact one_le_exp_iff.mpr (by nlinarith)
  · positivity

def excursion (Y : S → A → ℝ) (i : S) (m l : ℕ) (R : ℝ) (v : List A) : Prop :=
  R < Q.partialSum Y i v (m+l) - Q.partialSum Y i v m

theorem segment_tail {s C : ℝ} (hs : 0 < s) (R : ℝ)
    (h : ∀ n : ℕ, ∀ i, Q.expect n i (fun v => exp (s*Q.accumulated Y i v)) ≤ C)
    (i : S) {n m l : ℕ} (hm : m+l ≤ n) :
    Q.probability n i (Q.excursion Y i m l R) ≤ C * exp (-s*R) := by
  have he : n = m+l+(n-(m+l)) := by omega
  let f := fun v => if Q.excursion Y i m l R v then (1:ℝ) else 0
  have hrw (v) : f v = f (v.take (m+l)) := by
    simp [f,excursion,partialSum,List.take_take]
  unfold probability
  change Q.expect n i f ≤ _
  rw [show Q.expect n i f = Q.expect n i (fun v => f (v.take (m+l))) by
    exact Q.expect_congr fun v _ _ => hrw v]
  conv_lhs => arg 2; rw [he]
  rw [expect_prefix,expect_split]
  refine le_trans ?_ (Q.expect_const m i (C * exp (-s*R))).le
  apply Q.expect_mono
  intro v hv
  refine le_trans ?_ (Q.tail l (Q.last i v) hs R (h l _))
  apply le_of_eq
  refine Q.expect_congr fun w hw _ => ?_
  simp [f,excursion,partialSum,← hv,← hw,← List.length_append,accumulated_append]

def good (Y : S → A → ℝ) (i : S) (R : ℝ) (v : List A) : Prop :=
  Q.accumulated Y i v ≤ 0 ∧ ∀ m l, m+l ≤ v.length →
    Q.partialSum Y i v (m+l) - Q.partialSum Y i v m ≤ R

theorem failed_good_bound {s d C : ℝ} (hs : 0 < s) (hd : 0 < d) (hc : 0 < C) (R : ℝ)
    (h : ∀ n : ℕ, ∀ i,
      Q.expect n i (fun v => exp (s*Q.accumulated Y i v)) ≤ C * exp (-d*n))
    (n : ℕ) (i : S) :
    Q.probability n i (fun v => ¬Q.good Y i R v) ≤
      C * exp (-d*n) + ((n:ℝ)+1)^2 * (C * exp (-s*R)) := by
  let F (z : ℕ × ℕ) := fun v => z.1+z.2 ≤ n ∧ Q.excursion Y i z.1 z.2 R v
  let D := range (n+1) ×ˢ range (n+1)
  have incl (v : List A) (hv : v.length = n) (hb : ¬Q.good Y i R v) :
      0 < Q.accumulated Y i v ∨ ∃ z ∈ D, F z v := by
    unfold good at hb
    by_cases h0 : Q.accumulated Y i v ≤ 0
    · have h' := (not_and.mp hb) h0
      push Not at h'
      obtain ⟨m,l,hml,hr⟩ := h'
      exact Or.inr ⟨(m,l),by simp [D]; omega,by omega,hr⟩
    · exact Or.inl (lt_of_not_ge h0)
  refine (Q.probability_mono incl).trans ((Q.probability_union _ _ _ _).trans (add_le_add ?_ ?_))
  · simpa only [mul_zero,exp_zero,mul_one] using Q.tail n i hs 0 (h n i)
  · refine (Q.probability_finite D n i F).trans ?_
    have h' (m : ℕ) (j : S) := (h m j).trans (mul_le_of_le_one_right hc.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))))
    have he : (D.card:ℝ) = ((n:ℝ)+1)^2 := by simp [D,sq]
    rw [← he,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z.1+z.2 ≤ n
    · exact (Q.probability_mono (fun _ _ hp => hp.2)).trans (Q.segment_tail hs R h' i hz)
    · simp [probability,F,hz,expect_const]
      positivity

end RenewableSelfRevision.Markov.Law
