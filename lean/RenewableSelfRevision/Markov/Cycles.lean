import RenewableSelfRevision.Markov.Covariance
import RenewableSelfRevision.Markov.Moments

/-! At zero drift, nonzero variance forces a positive circuit.
A constructive alternative to decomposing stationary flows. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
open scoped InnerProductSpace Classical

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) {M : S → A → E} {x : E}

theorem admissible_append (i : S) (v w : List A) :
    Q.admissible i (v++w) ↔ Q.admissible i v ∧ Q.admissible (Q.last i v) w := by
  induction v generalizing i with
  | nil => simp [admissible,last]
  | cons a v ih => rw [List.cons_append,admissible,admissible,last,ih,and_assoc]

theorem flat_row (hm : ∀ i, Q.row M i = 0) (i : S)
    (h : ¬∃ a, 0 < Q.p i a ∧ 0 < ⟪M i a,x⟫_ℝ) (a : A) (ha : 0 < Q.p i a) :
    ⟪M i a,x⟫_ℝ = 0 := by
  have hn (k : A) : Q.p i k * ⟪M i k,x⟫_ℝ ≤ 0 := by
    rcases (Q.nn i k).eq_or_lt with he|hk
    · simp [← he]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le
      (le_of_not_gt fun h' => h ⟨k,hk,h'⟩)
  have he := congrArg (fun y => ⟪y,x⟫_ℝ) (hm i)
  simp only [row,sum_inner,real_inner_smul_left,inner_zero_left] at he
  have he' := (sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp he a (mem_univ _)
  exact (mul_eq_zero.mp he').resolve_left ha.ne'

theorem positive_walk (hm : ∀ i, Q.row M i = 0) {j : S} {a : A} (ha : 0 < Q.p j a)
    (hx : ⟪M j a,x⟫_ℝ ≠ 0) (i : S) :
    ∃ w, Q.admissible i w ∧ 0 < ⟪Q.accumulated M i w,x⟫_ℝ := by
  have one (k) (e : ∃ c, 0 < Q.p k c ∧ 0 < ⟪M k c,x⟫_ℝ) :
      ∃ w, Q.admissible k w ∧ 0 < ⟪Q.accumulated M k w,x⟫_ℝ := by
    obtain ⟨c,hc,h⟩ := e
    exact ⟨[c],⟨hc,trivial⟩,by simpa only [accumulated,add_zero] using h⟩
  induction Q.reach i j using Relation.ReflTransGen.head_induction_on with
  | refl => exact one j (by_contra fun h => hx (Q.flat_row hm j h a ha))
  | @head k l hop _ ih =>
    by_cases h : ∃ c, 0 < Q.p k c ∧ 0 < ⟪M k c,x⟫_ℝ
    · exact one k h
    obtain ⟨c,hc,rfl⟩ := hop
    obtain ⟨w,hw,hh⟩ := ih
    refine ⟨c::w,⟨hc,hw⟩,?_⟩
    rw [accumulated,inner_add_left,Q.flat_row hm k h c hc,zero_add]
    exact hh

variable [Fintype S] (o : S)

theorem positive_cycle (hp : ∀ i, ∃ w, Q.admissible i w ∧ 0 < ⟪Q.accumulated M i w,x⟫_ℝ)
    (j : S) :
    ∃ i w, Q.admissible i w ∧ Q.last i w = i ∧ 0 < ⟪Q.accumulated M i w,x⟫_ℝ := by
  choose v hv he using hp
  let f (i) := Q.last i (v i)
  let V (m : ℕ) := f^[m] j
  have hs (m : ℕ) : V (m+1) = Q.last (V m) (v (V m)) :=
    Function.iterate_succ_apply' f m j
  have step (m n : ℕ) (h : m < n) :
      ∃ w, Q.admissible (V m) w ∧ Q.last (V m) w = V n ∧
        0 < ⟪Q.accumulated M (V m) w,x⟫_ℝ := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨v _,hv _,(hs m).symm,he _⟩
    | succ n _ ih =>
      obtain ⟨w,hw,hl,hx⟩ := ih
      refine ⟨w++v (V n),?_,?_,?_⟩
      · rw [admissible_append,hl]; exact ⟨hw,hv _⟩
      · rw [last_append,hl,← hs]
      · rw [accumulated_append,hl,inner_add_left]
        exact add_pos hx (he _)
  obtain ⟨m,n,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite V
  have h : ∃ m n, m < n ∧ V m = V n := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨m,n,h,eq⟩
    · exact ⟨n,m,h,eq.symm⟩
  obtain ⟨k,l,lt,eq'⟩ := h
  obtain ⟨w,hw,hl,hx⟩ := step k l lt
  exact ⟨V k,w,hw,hl.trans eq'.symm,hx⟩

theorem variance_iff_cycle (Y : S → A → E) (hY : Q.center o (Q.row Y) = 0) (z : E) :
    0 < ⟪Q.scatter o (Q.correct o Y) z,z⟫_ℝ ↔
      ∃ i w, Q.admissible i w ∧ Q.last i w = i ∧ 0 < ⟪Q.accumulated Y i w,z⟫_ℝ := by
  constructor
  · intro hp
    have hex : ¬∀ i a, 0 < Q.p i a → ⟪Q.correct o Y i a,z⟫_ℝ = 0 :=
      fun h => hp.ne' ((Q.scatter_zero o _ _).mpr h)
    push Not at hex
    obtain ⟨j,a,ha,hx⟩ := hex
    obtain ⟨i,w,hw,hc,hpos⟩ := Q.positive_cycle
      (Q.positive_walk (Q.correct_centered o hY) ha hx) j
    rw [Q.no_endpoint_charge o Y i w hc] at hpos
    exact ⟨i,w,hw,hc,hpos⟩
  · rintro ⟨i,w,h,hc,hp⟩
    exact Q.directional_positive o Y z h hc hp

end RenewableSelfRevision.Markov.Law
