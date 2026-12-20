import RenewableSelfRevision.Markov.Payments

/-! Translate between the list of individual transfers and the endpoint
clock on which an action is a single step. Empty lists are allowed. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve
variable {S A : Type*} [Fintype A] (Q : Law S A) (L : S → A → List ℝ)

def net (L : S → A → List ℝ) (i : S) (a : A) := (L i a).sum

def book (i : S) : List A → List ℝ
  | [] => []
  | a::w => L i a ++ book (Q.dest i a) w

theorem book_append (i : S) (w v : List A) :
    Q.book L i (w++v) = Q.book L i w ++ Q.book L (Q.last i w) v := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,book,book,last,ih,List.append_assoc]

theorem book_sum (i : S) (w : List A) :
    (Q.book L i w).sum = Q.accumulated (net L) i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [book,List.sum_append,ih,accumulated,net]

def completed (i : S) : List A → ℕ → ℕ
  | [], _ => 0
  | a::w, k => if k < (L i a).length then 0 else
        completed (Q.dest i a) w (k-(L i a).length) + 1

theorem completed_le (i : S) (w : List A) (k : ℕ) :
    Q.completed L i w k ≤ w.length := by
  induction w generalizing i k with
  | nil => rfl
  | cons a w ih =>
    rw [completed,List.length_cons]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

theorem completed_mono (i : S) (w : List A) : Monotone (Q.completed L i w) := by
  induction w generalizing i with
  | nil => exact fun _ _ _ => le_rfl
  | cons a w ih =>
    intro k l h
    rw [completed,completed]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.succ_le_succ (ih _ (Nat.sub_le_sub_right h _))

def boundedLists (L : S → A → List ℝ) (K : ℝ) :=
  ∀ i a k, |((L i a).take k).sum| ≤ K

theorem prefix_error {K : ℝ} (hK : 0 ≤ K) (hL : boundedLists L K)
    (i : S) (w : List A) (k : ℕ) :
    |((Q.book L i w).take k).sum -
      Q.partialSum (net L) i w (Q.completed L i w k)| ≤ K := by
  induction w generalizing i k with
  | nil => simpa [book,partialSum,accumulated] using hK
  | cons a w ih =>
    rw [book,completed]
    split_ifs with h
    · rw [List.take_append_of_le_length h.le]
      simpa only [partialSum,List.take_zero,accumulated,sub_zero] using hL i a k
    · rw [List.take_append,List.take_of_length_le (le_of_not_gt h),List.sum_append,
        partialSum,List.take_succ_cons,accumulated,net,add_sub_add_left_eq_sub]
      exact ih _ _

theorem boundary_lower {x : ℝ} (hx : 0 ≤ x) (i : S) (w : List A) (m : ℕ) :
    Q.accumulated (net L) i w - Q.partialSum (net L) i w m ≤ run x (Q.book L i w) := by
  have he : Q.book L i w =
      Q.book L i (w.take m) ++ Q.book L (Q.last i (w.take m)) (w.drop m) := by
    rw [← book_append,List.take_append_drop]
  have h := ((run_le hx _ _).mp (le_refl (run x (Q.book L i w)))).2 _ _ he
  rw [← book_sum,partialSum,← book_sum,he,List.sum_append,add_sub_cancel_left]
  rwa [← he]

theorem segment_correction {K : ℝ} (hK : 0 ≤ K) (hL : boundedLists L K)
    (i : S) (w : List A) (l k : ℕ) :
    ((Q.book L i w).take k).sum - ((Q.book L i w).take l).sum ≤
      Q.partialSum (net L) i w (Q.completed L i w k) -
      Q.partialSum (net L) i w (Q.completed L i w l) + 2*K := by
  linarith only [(abs_le.mp (Q.prefix_error L hK hL i w k)).2,
    (abs_le.mp (Q.prefix_error L hK hL i w l)).1]

theorem any_interval {K R : ℝ} (hK : 0 ≤ K) (hL : boundedLists L K)
    {i : S} {w : List A} (hg : Q.good (net L) i R w)
    (a b c : List ℝ) (h : Q.book L i w = a ++ b ++ c) :
    b.sum ≤ R+2*K := by
  let l := Q.completed L i w a.length
  let k := Q.completed L i w (a++b).length
  have hl : l ≤ k := Q.completed_mono L i w (by simp)
  have he : l+(k-l) = k := Nat.add_sub_of_le hl
  have hu := hg.2 l (k-l) (he.trans_le (Q.completed_le L i w _))
  rw [he] at hu
  have hv := (Q.segment_correction L hK hL i w a.length (a++b).length).trans
    (add_le_add_right hu _)
  rw [h,List.take_left,List.append_assoc,List.take_left,List.sum_append,add_sub_cancel_left] at hv
  exact hv

theorem reserve_reset {K R B x : ℝ} (hK : 0 ≤ K) (hL : boundedLists L K)
    (hx : 0 ≤ x) (hxB : x ≤ B/3) (hr : R+2*K ≤ B/3)
    {i : S} {w : List A} (hg : Q.good (net L) i R w) :
    funded B (B-x) (Q.book L i w) ∧ run x (Q.book L i w) ≤ B/3 := by
  rw [funded_iff hx,run_le hx]
  have h (a b c : List ℝ) (e : Q.book L i w = a++b++c) :=
    (Q.any_interval L hK hL hg a b c e).trans hr
  constructor
  · intro u v e
    rw [run_le hx]
    refine ⟨?_,?_⟩
    · have h' := h [] u v e
      linarith
    · intro a b g
      have h' := h a b v (by rw [g] at e; exact e)
      linarith
  · refine ⟨?_,fun a b e => h a b [] (by simp [e])⟩
    rw [book_sum]
    exact (add_le_of_nonpos_right hg.1).trans hxB

end RenewableSelfRevision.Markov.Law
