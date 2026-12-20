import RenewableSelfRevision.Stroke.Target

/-! A finite-mode current window. The estimate allows periodic laws. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] (M : Block S A)
  (Y : S → A → ℝ) (o : S) {ε s r m C : ℝ} {w : List A}
variable (Q : Law S A)

omit [Nonempty S] in
theorem bad_tail (Z : S → A → ℝ) (hz : Q.center o (Q.row Z) < 0) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Q.probability n o (fun w => 0 < Q.accumulated Z o w) ≤ ε := by
  obtain ⟨s,d,C,hs,hd,_,h⟩ := Q.negative_moment o hz
  have ht := ((Perron.exp_decay hd 0).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const he] with n hn
  have hh := Q.tail n o hs 0 (h n o)
  rw [mul_zero,Real.exp_zero,mul_one] at hh
  exact hh.trans (by simpa using hn.le)

omit [Nonempty S] in
theorem signed_tail (a b : ℝ) (hb : a*Q.mean o (Q.row Y) < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Q.probability n o
      (fun w => b*w.length < a*Q.accumulated Y o w) ≤ ε := by
  let Z := fun i j => a*Y i j-b
  have hz : Q.center o (Q.row Z) < 0 := by
    have hu (i : S) : Q.row Z i = a*Q.row Y i - b := by
      simp only [row,Z,smul_eq_mul,mul_sub,mul_left_comm (Q.p i _) a,sum_sub_distrib,
        ← sum_mul,← mul_sum,Q.total,one_mul]
    rw [Q.mean_weight] at hb
    simp only [center,hu,smul_eq_mul,mul_sub,mul_left_comm (Q.weight o _) a,sum_sub_distrib,
      ← sum_mul,← mul_sum,Q.weight_sum,one_mul]
    exact sub_neg.mpr hb
  have hh (i : S) (w : List A) : Q.accumulated Z i w = a*Q.accumulated Y i w - b*w.length := by
    induction w generalizing i with
    | nil => simp [accumulated]
    | cons j w ih => rw [accumulated,ih,accumulated,List.length_cons,Nat.cast_succ]; unfold Z; ring
  simpa only [hh,sub_pos] using bad_tail o Q Z hz he

omit [Nonempty S] in
theorem typical (hr : 0 < r)
    (hμ : |Q.mean o (Q.row Y)| < ε) (hs : s*Q.mean o (Q.row Y) ≤ 0) :
    ∀ᶠ n : ℕ in atTop,
      1/2 ≤ Q.probability n o (fun w => |Q.accumulated Y o w| ≤ ε*w.length ∧
        s*Q.accumulated Y o w ≤ r*w.length) := by
  have hd : (0:ℝ) < 1/6 := by norm_num
  have h1 := signed_tail Y o Q 1 ε (by linarith [(abs_lt.mp hμ).2]) hd
  have h2 := signed_tail Y o Q (-1) ε (by linarith [(abs_lt.mp hμ).1]) hd
  have h3 := signed_tail Y o Q s r (hs.trans_lt hr) hd
  filter_upwards [h1,h2,h3] with n h1 h2 h3
  let P := fun w => ε*(List.length (α:=A) w) < 1*Q.accumulated Y o w
  let H := fun w => ε*(List.length (α:=A) w) < -1*Q.accumulated Y o w
  let F := fun w => r*(List.length (α:=A) w) < s*Q.accumulated Y o w
  let G := fun w => |Q.accumulated Y o w| ≤ ε*w.length ∧ s*Q.accumulated Y o w ≤ r*w.length
  have h0 : 1 ≤ Q.probability n o G + Q.probability n o P +
      Q.probability n o H + Q.probability n o F := by
    unfold probability
    rw [← expect_add,← expect_add,← expect_add]; nth_rw 1 [← Q.expect_const n o (1:ℝ)]
    refine Q.expect_mono fun w _ => ?_
    have he : G w ∨ P w ∨ H w ∨ F w := by
      by_contra! h
      simp only [P,H,F,G,not_lt,one_mul,neg_one_mul] at h
      exact h.1 ⟨abs_le.mpr ⟨by linarith [h.2.2.1],h.2.1⟩,h.2.2.2⟩
    by_cases h : G w <;> by_cases i : P w <;> by_cases j : H w <;> by_cases k : F w <;>
      norm_num [h,i,j,k]
    tauto
  change 1/2 ≤ Q.probability n o G
  change Q.probability n o P ≤ _ at h1
  change Q.probability n o H ≤ _ at h2
  change Q.probability n o F ≤ _ at h3
  linarith

end RenewableSelfRevision.Stroke
