import RenewableSelfRevision.Order.Block

/-!
# Repeating return blocks on the original histories

The displacement is cumulative and the companions carry their actual stock.
The event constrained over a complete word implies the same event on every
shorter prefix, allowing the last block to be cut at an arbitrary horizon.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve
open scoped Classical

variable {S A E κ : Type*} [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (L : κ → S → A → List ℝ)
    {M : S → A → E} {c p C B : ℝ} {i : S} {x : E} {y : κ → ℝ} {u w : List A}

theorem prob_supported {n : ℕ} {P R : List A → Prop}
    (h : ∀ w, w.length = n → Q.admissible i w → P w → R w) :
    Q.probability n i P ≤ Q.probability n i R := by
  have he : Q.probability n i P = Q.probability n i (fun w => Q.admissible i w ∧ P w) :=
    Q.expect_congr fun w _ ha => by simp [ha]
  rw [he]
  exact Q.probability_mono fun w hw hp => h w hw hp.1 hp.2

theorem prob_iterate {m n : ℕ} {P R : List A → Prop}
    (h : ∀ u, u.length = m → Q.admissible i u → P u →
      p ≤ Q.probability n (Q.last i u) (fun w => R (u++w))) :
    Q.probability m i P * p ≤ Q.probability (m+n) i R := by
  unfold probability
  rw [expect_split]
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  simp only [smul_eq_mul,mul_assoc]
  rcases (Q.weightPath_nn i u).eq_or_lt with hz|hh
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hh.le
  split_ifs with hP
  · rw [one_mul]
    exact h u ((mem_histories _ _).mp hu) ((Q.weightPath_pos ..).mp hh) hP
  · rw [zero_mul]
    exact prob_nonneg Q n (Q.last i u) (fun w => R (u++w))

def retained (L : κ → S → A → List ℝ) (M : S → A → E) (B C c : ℝ)
    (i : S) (x : E) (y : κ → ℝ) (w : List A) :=
  (∀ k, ‖x + Q.partialSum M i w k‖ ≤ (1+c)*C) ∧
  ∀ j, funded B (B-y j) (Q.book (L j) i w)

omit [InnerProductSpace ℝ E] in
theorem retained_prefix (h : retained Q L M B C c i x y (u++w)) :
    retained Q L M B C c i x y u := by
  constructor
  · intro k
    have hh := h.1 (min k u.length)
    rw [partialSum,List.take_append_of_le_length (min_le_right _ _),
      ← List.take_take, List.take_length] at hh
    exact hh
  · intro j
    have hj := h.2 j
    rw [book_append,paid_join] at hj
    exact hj.1

omit [InnerProductSpace ℝ E] in
theorem retained_join (hx : ‖x‖ ≤ C) (hu : block Q L M C c i x u)
    (hy : ∀ j, funded B (B-y j) (Q.book (L j) i u))
    (hw : retained Q L M B C c (Q.last i u) (x + Q.accumulated M i u) (Q.balances L y i u) w) :
    retained Q L M B C c i x y (u++w) := by
  constructor
  · intro k
    rcases le_total k u.length with hk|hk
    · rw [partialSum,List.take_append_of_le_length hk]
      exact (norm_add_le _ _).trans ((add_le_add hx (hu.2.1 k)).trans_eq (by ring))
    · rw [partialSum,List.take_append,List.take_of_length_le hk,accumulated_append,← add_assoc]
      exact hw.1 _
  · intro j
    rw [book_append,paid_join,sub_sub_cancel]
    exact ⟨hy j,hw.2 j⟩

variable [Fintype S] (o : S)

theorem retained_lower (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (hb : ∀ i, ∀ x ∈ carrier Q o M, ‖x‖ ≤ C →
      p ≤ Q.probability (horizon 1 C) i (block Q L M C c i x))
    (hs : ∀ i w, Q.checks L C i w → ∀ y, holds B y →
      (∀ j, funded B (B-y j) (Q.book (L j) i w)) ∧ holds B (Q.balances L y i w))
    (k : ℕ) (i : S) (hx : x ∈ carrier Q o M) (hx' : ‖x‖ ≤ C) (hy : holds B y) :
    p^k ≤ Q.probability (k*horizon 1 C) i (retained Q L M B C c i x y) := by
  induction k generalizing i x y with
  | zero =>
    have hh : retained Q L M B C c i x y [] := by
      refine ⟨fun k => ?_, fun j => ?_⟩
      · simp only [partialSum,List.take_nil,accumulated,add_zero]
        nlinarith
      · exact ⟨sub_nonneg.mpr ((hy j).2.trans (by linarith)), sub_le_self _ (hy j).1⟩
    simp [probability, expect_zero,hh]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ', Nat.add_comm (k * horizon 1 C)]
    refine (mul_le_mul_of_nonneg_right (hb i x hx hx') (pow_nonneg hp.le k)).trans
      (prob_iterate Q (fun u _ ha hu => ?_))
    obtain ⟨hpay,hnext⟩ := hs i u hu.2.2 y hy
    refine (ih (Q.last i u) ((carrier Q o M).add_mem hx (path_mem Q o M ha))
      hu.1 hnext).trans (Q.probability_mono ?_)
    exact fun w _ hw => retained_join Q L hx' hu hpay hw

omit [Fintype S] [InnerProductSpace ℝ E] in
theorem retained_at_cut (h : retained Q L M B C c i x y w) (n : ℕ) :
    retained Q L M B C c i x y (w.take n) :=
  retained_prefix Q L (w := w.drop n) (by rwa [List.take_append_drop])

theorem retained_horizon (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (hb : ∀ i, ∀ x ∈ carrier Q o M, ‖x‖ ≤ C →
      p ≤ Q.probability (horizon 1 C) i (block Q L M C c i x))
    (hs : ∀ i w, Q.checks L C i w → ∀ y, holds B y →
      (∀ j, funded B (B-y j) (Q.book (L j) i w)) ∧ holds B (Q.balances L y i w))
    (k n : ℕ) (hn : n ≤ k*horizon 1 C) (i : S) :
    p^k ≤ Q.probability n i (retained Q L M B C c i 0 0) := by
  let P := retained Q L M B C c i 0 0
  have he : Q.probability (k*horizon 1 C) i (fun w => P (w.take n)) =
      Q.probability n i P := by
    have hh := Q.expect_prefix n (k*horizon 1 C-n) i (fun w => if P w then (1:ℝ) else 0)
    rwa [Nat.add_sub_of_le hn] at hh
  refine le_trans ?_ he.le
  refine (retained_lower Q L o hB hC hc hp hb hs k i (Submodule.zero_mem _)
    (by simpa using hC.le) (fun _ => ⟨le_rfl,by change (0:ℝ) ≤ B/3; positivity⟩)).trans
    (Q.probability_mono ?_)
  exact fun _ _ h => retained_at_cut Q L h n

end RenewableSelfRevision.Order
