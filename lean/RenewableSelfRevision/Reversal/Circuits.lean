import RenewableSelfRevision.Reversal.Coboundary
import RenewableSelfRevision.Perron.Bounded

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (J : S → A → ℝ) (o : S)

theorem vanishes (hz : mean J o Q = 0)
    (hn : ∀ i a, 0 < Q.p i a → 0 ≤ J i a) :
    ∀ i a, 0 < Q.p i a → J i a = 0 := by
  have he (i : S) (a : A) : 0 ≤ Q.p i a * J i a := by
    rcases (Q.nn i a).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (hn _ _ h)
  intro i a ha
  have hh : Q.row J i = 0 := by
    have h1 (j : S) : 0 ≤ Q.row J j := sum_nonneg fun b _ => he j b
    exact (h1 i).eq_or_lt.resolve_right (fun hp => (Q.mean_strict o h1 i hp).ne' hz) |>.symm
  simp only [row,smul_eq_mul] at hh
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun b _ => he i b).mp hh a
    (mem_univ _))).resolve_left ha.ne'

theorem potential (hz : mean J o Q = 0) (hn : ¬ positiveCircuit Q J) :
    ∃ φ : S → ℝ, ∀ i a, 0 < Q.p i a → J i a = φ i - φ (Q.dest i a) := by
  obtain ⟨C,_,hb⟩ := closed_bound Q J hn
  let scores (i : S) := {y | ∃ w, Q.admissible i w ∧ y = Q.accumulated J i w}
  have h1 (i : S) : (scores i).Nonempty := ⟨0,[],trivial,rfl⟩
  have h2 (i : S) : BddAbove (scores i) := by
    refine ⟨C,?_⟩
    rintro y ⟨w,hw,rfl⟩
    exact hb i w hw
  let φ (i : S) := sSup (scores i)
  let Y := fun i a => φ i - φ (Q.dest i a) - J i a
  have he (i : S) (a : A) (ha : 0 < Q.p i a) : 0 ≤ Y i a := by
    have ht : φ (Q.dest i a) ≤ φ i - J i a := by
      apply csSup_le (h1 _)
      rintro y ⟨w,hw,rfl⟩
      have hh := le_csSup (h2 i) (show Q.accumulated J i (a::w) ∈ scores i from
        ⟨a::w,⟨ha,hw⟩,rfl⟩)
      rw [accumulated] at hh
      unfold φ
      linarith
    unfold Y
    linarith
  have hy : mean Y o Q = 0 := by
    rw [(affine_law (Q := Q) (W := Y) (J := J) o (-1) 0 φ
      (fun i a _ => by unfold Y; ring)).1,hz]
    ring
  exact ⟨φ,fun i a ha => (sub_eq_zero.mp (vanishes _ _ o hy he i a ha)).symm⟩

theorem circulation (hz : mean J o Q = 0) :
    positiveCircuit Q J ↔ 0 < covariance J J o Q := by
  constructor
  · rintro ⟨i,w,ha,hloop,hp⟩
    let D := innovation J o Q
    have hg : mean (fun i a => D i a*D i a) o Q = covariance J J o Q := rfl
    have hn (i : S) (a : A) : 0 ≤ D i a*D i a := mul_self_nonneg _
    by_contra ht
    have he : mean (fun i a => D i a*D i a) o Q = 0 := by
      refine le_antisymm (hg.trans_le (le_of_not_gt ht)) ?_
      rw [Sensitivity.mean,mean_weight]
      exact sum_nonneg fun j _ => mul_nonneg (Q.weight_pos _ _).le
        (sum_nonneg fun b _ => mul_nonneg (Q.nn _ _) (hn j b))
    have hh := vanishes _ _ o he (fun j b _ => hn j b)
    have hu : ∀ j v, Q.admissible j v →
        Q.accumulated J j v = solution J o Q j - solution J o Q (Q.last j v) := by
      intro j v
      induction v generalizing j with
      | nil => simp [accumulated,last]
      | cons a v ih =>
        intro h
        have h0 : D j a = 0 := mul_self_eq_zero.mp (hh j a h.1)
        rw [accumulated,last,ih _ h.2]
        unfold D innovation at h0
        linarith
    rw [hu i w ha,hloop,sub_self] at hp
    exact lt_irrefl _ hp
  · intro hp
    by_contra ht
    obtain ⟨φ,hφ⟩ := potential _ _ o hz ht
    have he := (affine_law (Q := Q) (W := J) (J := J) o 0 0 φ
      (fun i a hi => by simpa using hφ i a hi)).2
    linarith

end RenewableSelfRevision.Reversal
