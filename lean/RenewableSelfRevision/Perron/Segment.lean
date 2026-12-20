import RenewableSelfRevision.Perron.Passage
import Mathlib.Analysis.SpecificLimits.Normed

/-! Bounds uniform in block length, with just one factor of the length
for the possible starting times of a drawdown. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block
open scoped Topology Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (Y : S → A → ℝ)

def after (F : S → List A → Prop) (i : S) (m : ℕ) (w : List A) : Prop :=
  F (Q.last i (w.take m)) (w.drop m)

theorem after_bound (F : S → List A → Prop) {n m : ℕ} (hm : m ≤ n) {C : ℝ}
    (h : ∀ i, Q.probability (n-m) i (F i) ≤ C) (i : S) :
    Q.probability n i (after Q F i m) ≤ C := by
  let f := fun w => if after Q F i m w then (1:ℝ) else 0
  change Q.expect n i f ≤ C
  have he : n = m+(n-m) := (Nat.add_sub_of_le hm).symm
  conv_lhs => arg 2; rw [he]
  rw [Q.expect_split]
  refine le_trans ?_ (Q.expect_const m i C).le
  apply Q.expect_mono
  intro v hv
  refine le_trans ?_ (h (Q.last i v))
  apply le_of_eq
  refine Q.expect_congr fun w _ _ => ?_
  simp [f,after,← hv]

def someTail (F : S → List A → Prop) (i : S) (w : List A) : Prop :=
  ∃ m ≤ w.length, after Q F i m w

theorem tails_bound (F : S → List A → Prop) {f : ℕ → ℝ}
    (h : ∀ l i, Q.probability l i (F i) ≤ f l) (n : ℕ) (i : S) :
    Q.probability n i (someTail Q F i) ≤ ∑ l ∈ range (n+1), f l := by
  let P := fun l w => after Q F i (n-l) w
  have hi (w : List A) (hw : w.length = n) (hb : someTail Q F i w) :
      ∃ l ∈ range (n+1), P l w := by
    obtain ⟨m,hm,hb⟩ := hb
    refine ⟨n-m,mem_range.mpr (by omega),?_⟩
    unfold P
    rwa [Nat.sub_sub_self (hw ▸ hm)]
  refine (Q.probability_mono hi).trans ((Q.probability_finite _ _ _ _).trans ?_)
  refine sum_le_sum fun l hl => after_bound Q F (Nat.sub_le n l) ?_ i
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hl))]
  exact h l

def bigSegment (i : S) (R : ℝ) :=
  someTail Q (fun j => crossing Q Y j R) i

def bigEnd (i : S) (R : ℝ) :=
  someTail Q (fun j v => R < Q.accumulated Y j v) i

variable [Fintype S] [Nonempty S]

theorem bigSegment_bound {t K R : ℝ} (ht : 0 < t)
    (hz : (shifted Q Y t).eigen.root = 1) (hk : ∀ i a, Y i a ≤ K) (hr : -K ≤ R)
    (n : ℕ) (i : S) :
    Q.probability n i (bigSegment Q Y i R) ≤
      ((n:ℝ)+1) * ((shifted Q Y t).distortion * exp (-t*R)) := by
  refine (tails_bound Q _ (fun l j => upper_hit Q Y ht hz hk hr l j) n i).trans_eq ?_
  simp

omit [Fintype S] [Nonempty S] in
theorem bigEnd_bound {s d C : ℝ} (hs : 0 < s) (hd : 0 < d) (hc : 0 < C)
    (h : ∀ l : ℕ, ∀ i, Q.expect l i (fun v => exp (s*Q.accumulated Y i v)) ≤ C * exp (-d*l))
    (R : ℝ) (n : ℕ) (i : S) :
    Q.probability n i (bigEnd Q Y i R) ≤
      C * (1-exp (-d))⁻¹ * exp (-s*R) := by
  refine (tails_bound Q _ (fun l j => Q.tail l j hs R (h l j)) n i).trans ?_
  rw [← sum_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (exp_pos _).le
  have he : exp (-d) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have he0 := (exp_pos (-d)).le
  simp_rw [mul_comm (-d),exp_nat_mul]
  rw [← tsum_geometric_of_lt_one he0 he]
  exact (summable_geometric_of_lt_one he0 he).sum_le_tsum _ (fun _ _ => pow_nonneg he0 _)

omit [Fintype S] [Nonempty S] in
theorem no_segment {i : S} {R : ℝ} {w : List A}
    (h : ¬bigSegment Q Y i R w) (m l : ℕ) (hml : m+l ≤ w.length) :
    Q.partialSum Y i w (m+l) - Q.partialSum Y i w m ≤ R := by
  rw [partialSum,partialSum,List.take_add,Q.accumulated_append,add_sub_cancel_left]
  apply le_of_not_gt
  intro hh
  exact h ⟨m,by omega,l,by rw [List.length_drop]; omega,hh⟩

omit [Fintype S] [Nonempty S] in
theorem no_end {i : S} {R : ℝ} {w : List A} (h : ¬bigEnd Q Y i R w)
    (m : ℕ) (hm : m ≤ w.length) :
    Q.accumulated Y i w - Q.partialSum Y i w m ≤ R := by
  have he : Q.accumulated Y i w = Q.accumulated Y i (w.take m) +
      Q.accumulated Y (Q.last i (w.take m)) (w.drop m) := by
    rw [← Q.accumulated_append,List.take_append_drop]
  rw [he,partialSum,add_sub_cancel_left]
  exact le_of_not_gt fun hh => h ⟨m,hm,hh⟩

end RenewableSelfRevision.Perron
