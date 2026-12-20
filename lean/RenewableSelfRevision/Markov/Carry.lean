import RenewableSelfRevision.Markov.Trace

/-! A constant buffer for all joins. The residual potential is carried at
the actual mode, so the error is charged once on any suffix. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
variable {S A : Type*} [Fintype A] (Q : Law S A) (L : S → A → List ℝ)
    {i : S} {K U x D D' : ℝ} {w : List A}

def covered (x : ℝ) (u : S → ℝ) (i : S) (K U D : ℝ) : Prop :=
  0 ≤ x ∧ x + u i ≤ D+K+U

theorem covered_prefix (u : S → ℝ) (hK : 0 ≤ K) (hL : boundedLists L K)
    (hu : ∀ j, |u j| ≤ U) (hc : covered x u i K U D)
    (hfirst : D + (Q.accumulated (net L) i w + u (Q.last i w) - u i) ≤ D')
    (hrest : ∀ m ≤ w.length, Q.accumulated (net L) i w + u (Q.last i w) -
        (Q.partialSum (net L) i w m + u (Q.last i (w.take m))) ≤ D') :
    covered (run x (Q.book L i w)) u (Q.last i w) K U D' := by
  refine ⟨end_nonneg hc.1 _,?_⟩
  rw [← le_sub_iff_add_le,run_le hc.1]
  constructor
  · rw [book_sum]
    linarith only [hc.2,hfirst]
  · intro a b he
    have hp := (abs_le.mp (Q.prefix_error L hK hL i w a.length)).1
    have e := Q.book_sum L i w
    have hb := hrest _ (Q.completed_le L i w a.length)
    have hz := (abs_le.mp (hu (Q.last i (w.take (Q.completed L i w a.length))))).2
    rw [he,List.take_left] at hp
    rw [he,List.sum_append] at e
    linarith only [hb,hp,e,hz]

omit [Fintype A] in
theorem covered_inside {u : S → ℝ} (hc : covered x u i K U D)
    (hu : ∀ j, |u j| ≤ U) (hL : boundedLists L K) (a : A) (k : ℕ) :
    run x ((L i a).take k) ≤ D+3*K+2*U := by
  have hx := (abs_le.mp (hu i)).1
  have hk := (abs_le.mp (hL i a k)).2
  rw [run_le hc.1]
  constructor
  · have hh := abs_nonneg ((List.take k (L i a)).sum)
    linarith only [hc.2,hx,hk,hh,hL i a k]
  · intro v r he
    have hl := (abs_le.mp (hL i a v.length)).1
    have hv : (L i a).take v.length = v := by
      have hh := congrArg (List.take v.length) he
      rw [List.take_take,List.take_left,min_eq_left (show v.length ≤ k from by
        have h := List.length_take_le k (L i a)
        rw [he,List.length_append] at h
        omega)] at hh
      exact hh
    rw [hv] at hl
    rw [he,List.sum_append] at hk
    linarith only [hc.1,hc.2,hx,hk,hl]

variable {B T : ℝ} {v : Time T → ℝ}

theorem carry_reflection (u : S → ℝ) (hK : 0 ≤ K) (hL : boundedLists L K)
    (hu : ∀ j, |u j| ≤ U) (hB : 0 < B) {d : ℝ}
    (hc : covered x u i K U (B*d)) (t : Time T)
    (hb : BddBelow (Set.range (fun s : Set.Iic t => v s.val)))
    (ht : B*v t = Q.accumulated (net L) i w + u (Q.last i w) - u i)
    (hs : ∀ m ≤ w.length, ∃ s : Set.Iic t, B*v s.val = Q.partialSum (net L) i w m +
      u (Q.last i (w.take m)) - u i)
    {y : ℝ} (hy : reflected d (v t) (Set.range (fun s : Set.Iic t => v s.val)) ≤ y) :
    covered (run x (Q.book L i w)) u (Q.last i w) K U (B*y) := by
  obtain ⟨he,hf⟩ := (reflected_le_iff hb).mp hy
  apply Q.covered_prefix L u hK hL hu hc
  · linarith only [ht,mul_le_mul_of_nonneg_left he hB.le]
  · intro m hm
    obtain ⟨s,h⟩ := hs m hm
    linarith only [h,ht,mul_le_mul_of_nonneg_left (hf _ ⟨s,rfl⟩) hB.le]

end RenewableSelfRevision.Markov.Law
