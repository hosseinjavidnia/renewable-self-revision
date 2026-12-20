import RenewableSelfRevision.Missed.Moment

/-! Common exponential inequalities on potential letters or the direct
bounded-gain assumption yield a gap uniform in capacity after the time limit. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

def Potential (p d : ℝ) (W : S → X → ℝ) :=
  ∀ i x, 1 ≤ W i x ∧ ∃ f : A → ℝ, (∀ a, 0 ≤ f a) ∧
    (∑ a, Q.p i a * f a) ≤ W i x * exp (-d) ∧
    ∀ a j y r b, R i x a j y r b → discount p b * W j y ≤ f a

theorem potential {W : S → X → ℝ} (hp : 0 ≤ p) (h : Potential Q R p c W)
    (hu : valid Q R p 0 n i x u) : u ≤ W i x * exp (-c*n) := by
  induction n generalizing i x u with
  | zero =>
    rw [valid] at hu
    simpa using hu.trans (h i x).1
  | succ n ih =>
    rw [valid] at hu
    obtain ⟨f,hf,hq,hb⟩ := (h i x).2
    refine le_trans (hu (fun a => f a*exp (-c*n))
      (fun a => mul_nonneg (hf a) (exp_pos _).le) ?_) ?_
    · intro a j y r b v ha hv
      have hh : 0 ≤ discount p b := by cases b <;> simp [discount,hp]
      rw [zero_mul,exp_zero,mul_one]
      exact (mul_le_mul_of_nonneg_left (ih hv) hh).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb _ _ _ _ _ ha) (exp_pos _).le)
    · simp_rw [← mul_assoc,← sum_mul]
      refine (mul_le_mul_of_nonneg_right hq (exp_pos _).le).trans_eq ?_
      rw [mul_assoc,← exp_add,Nat.cast_succ]
      ring_nf

def Carried (Y : S → A → ℝ) (K : ℝ) (stock : S → X → ℝ) :=
  (∀ i x, 0 ≤ stock i x) ∧
  ∀ i x a j y r b, R i x a j y r b →
    (b = false → j = Q.dest i a ∧ stock j y ≤ stock i x - Y i a) ∧
    (b = true → stock j y ≤ stock i x + K)

variable [Fintype S] (Y : S → A → ℝ) (o : S)

theorem gain (hp : 0 ≤ p) (hp' : p < 1) (hm : 0 < Q.mean o (Q.row Y)) (K : ℝ) :
    ∃ s d H : ℝ, 0 < s ∧ 0 < d ∧ 0 < H ∧
    ∀ (T : Rule S A X) stock, Carried Q T Y K stock →
      ∀ n i x u, valid Q T p 0 n i x u →
        u ≤ exp (s*(stock i x+2*H) - d*n) := by
  let Z := fun i a => -Y i a
  let U := Q.corrector o (Q.row Z)
  have he : Q.center o (Q.row Z) < 0 := by
    rw [Q.mean_weight] at hm
    simpa [center,row,Z,smul_eq_mul,Finset.sum_neg_distrib] using neg_lt_zero.mpr hm
  obtain ⟨H,hH,hU⟩ := finite_bound U
  obtain ⟨s,d,hs,hd,hq,hg⟩ := moment Q Z o he hp' (K+2*H)
  refine ⟨s,d,H,hs,hd,hH,?_⟩
  intro T stock h
  let W := fun i x => exp (s*(stock i x+H+U i))
  have hw : Potential Q T p d W := by
    intro i x
    have hu := abs_le.mp (hU i)
    refine ⟨one_le_exp_iff.mpr (mul_nonneg hs.le (by linarith [h.1 i x])),
      fun a => W i x * exp (s * Q.correct o Z i a),fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le,?_,?_⟩
    · simp_rw [mul_left_comm (Q.p i _) (W i x),← mul_sum]
      exact mul_le_mul_of_nonneg_left (hq i) (exp_pos _).le
    · intro a j y r b hb
      obtain ⟨h0,h1⟩ := h.2 _ _ _ _ _ _ _ hb
      cases b
      · obtain ⟨rfl,hx⟩ := h0 rfl
        simp only [discount,Bool.false_eq_true,if_false,one_mul,W,← exp_add,exp_le_exp,← mul_add]
        apply mul_le_mul_of_nonneg_left _ hs.le
        change stock _ y + H + U _ ≤ stock i x + H + U i + (-Y i a + U _ - U i)
        linarith
      · have hv := mul_le_mul_of_nonneg_left (hg i a) (exp_pos (s*(stock i x+H+U i))).le
        change p * W j y ≤ _
        refine le_trans ?_ hv
        rw [mul_left_comm _ p,← exp_add,← mul_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [h1 rfl,(abs_le.mp (hU j)).2]) hs.le)) hp
  intro n i x u hu
  refine (potential Q T hp hw hu).trans ?_
  unfold W
  rw [← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hU i)).2 hs.le]

end RenewableSelfRevision.Missed
