import RenewableSelfRevision.Perron.Segment

/-! A regenerative event for a single ordered reserve. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block Reserve
open scoped Topology Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (L : S → A → List ℝ)

def bad (Y : S → A → ℝ) (K B : ℝ) (i : S) (w : List A) : Prop :=
  crossing Q Y i (2*B/3-K) w ∨ bigSegment Q Y i (B-2*K) w ∨
    0 < Q.accumulated Y i w ∨ bigEnd Q Y i (B/3-K) w

theorem reset {K B x : ℝ} (hK : 0 ≤ K) (hL : boundedLists L K)
    (hx : 0 ≤ x) (hxB : x ≤ B/3) {i : S} {w : List A}
    (h : ¬bad Q (net L) K B i w) :
    funded B (B-x) (Q.book L i w) ∧ run x (Q.book L i w) ≤ B/3 := by
  simp only [bad,not_or,not_lt] at h
  obtain ⟨hp,hs,hu,he⟩ := h
  have hg : Q.good (net L) i (B-2*K) w := ⟨hu,no_segment Q _ hs⟩
  rw [funded_iff hx,run_le hx]
  constructor
  · intro u v huv
    rw [run_le hx]
    constructor
    · have h1 := (abs_le.mp (Q.prefix_error L hK hL i w u.length)).2
      have h2 : Q.partialSum (net L) i w (Q.completed L i w u.length) ≤ 2*B/3-K :=
        le_of_not_gt fun hh => hp ⟨_,Q.completed_le L i w u.length,hh⟩
      rw [huv,List.take_left] at h1
      linarith
    · intro a b hab
      rw [hab] at huv
      linarith [Q.any_interval L hK hL hg a b v huv]
  · rw [book_sum]
    refine ⟨(add_le_of_nonpos_right hu).trans hxB,?_⟩
    intro a b hab
    have h1 := (abs_le.mp (Q.prefix_error L hK hL i w a.length)).1
    have h2 := no_end Q _ he _ (Q.completed_le L i w a.length)
    rw [← Q.book_sum L i w,hab,List.sum_append] at h2
    rw [hab,List.take_left] at h1
    linarith

theorem safe_no_hit {B x : ℝ} (hx : 0 ≤ x) {i : S} {w : List A}
    (h : funded B (B-x) (Q.book L i w)) : ¬crossing Q (net L) i B w := by
  rw [funded_iff hx] at h
  rintro ⟨m,_,hm⟩
  have hh := h (Q.book L i (w.take m)) (Q.book L (Q.last i (w.take m)) (w.drop m))
    (by rw [← Q.book_append,List.take_append_drop])
  have he := ((run_le hx _ _).mp hh).1
  rw [book_sum] at he
  unfold partialSum at hm
  linarith

variable [Fintype S] [Nonempty S] (Y : S → A → ℝ) (o : S)

theorem bad_bound {t K B s d C : ℝ} (ht : 0 < t) (hz : (shifted Q Y t).eigen.root = 1)
    (hk : ∀ i a, Y i a ≤ K) (hb : 0 ≤ B) (hK : K ≤ B)
    (hs : 0 < s) (hd : 0 < d) (hc : 0 < C)
    (h : ∀ l : ℕ, ∀ i, Q.expect l i (fun v => exp (s*Q.accumulated Y i v)) ≤ C * exp (-d*l))
    (n : ℕ) (i : S) :
    Q.probability n i (bad Q Y K B i) ≤
      (shifted Q Y t).distortion * exp (-t*(2*B/3-K)) +
      (((n:ℝ)+1) * ((shifted Q Y t).distortion * exp (-t*(B-2*K))) +
        (C * exp (-d*n) + C * (1-exp (-d))⁻¹ * exp (-s*(B/3-K)))) := by
  unfold bad
  refine (Q.probability_union _ _ _ _).trans (add_le_add
    (upper_hit Q Y ht hz hk (by linarith) n i) ?_)
  refine (Q.probability_union _ _ _ _).trans (add_le_add
    (bigSegment_bound Q Y ht hz hk (by linarith) n i) ?_)
  refine (Q.probability_union _ _ _ _).trans (add_le_add ?_ (bigEnd_bound Q Y hs hd hc h _ n i))
  simpa only [mul_zero,exp_zero,mul_one] using Q.tail n i hs 0 (h n i)

end RenewableSelfRevision.Perron
