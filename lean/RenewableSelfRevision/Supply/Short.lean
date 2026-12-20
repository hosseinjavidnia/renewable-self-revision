import RenewableSelfRevision.Supply.Switching

/-! z is a remaining mark allowance under a subtraction of r per step.
The induction allows arbitrary actions at every history, randomized
choices, and discarded continuations. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Options
open Markov Markov.Law Finset Filter Real Topology
open scoped Classical
variable {S A M : Type*} [Fintype A] (D : Options S A M) {r : ℝ}

def short (r : ℝ) : ℕ → S → ℝ → ℝ → Prop
  | 0,_,z,x => x ≤ if 0 ≤ z then 1 else 0
  | n+1,i,z,x => ∀ y : ℝ, 0 ≤ y → (∀ m : Option M, ∀ w : A → ℝ,
      (∀ a, short r n (D.dest i m a) (z+r-D.mark i m a) (w a)) →
      ∑ a, D.p i m a * w a ≤ y) → x ≤ y

theorem single (n : ℕ) (i : S) (z : ℝ) (m : Option M) (w : A → ℝ)
    (h : ∀ a, D.short r n (D.dest i m a) (z+r-D.mark i m a) (w a)) :
    D.short r (n+1) i z (∑ a, D.p i m a * w a) := by
  rw [short]
  exact fun _ _ ht => ht m w h

theorem mixture {T : Type*} [Fintype T] {n : ℕ} {i : S} {z : ℝ} {a x : T → ℝ}
    (ha : ∀ j, 0 ≤ a j) (ht : ∑ j, a j ≤ 1) (hx : ∀ j, D.short r n i z (x j)) :
    D.short r n i z (∑ j, a j * x j) := by
  have cmp (y : ℝ) (hy : 0 ≤ y) (h : ∀ j, x j ≤ y) : ∑ j, a j * x j ≤ y :=
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (ha j))).trans (by
      rw [←sum_mul]; exact mul_le_of_le_one_left hy ht)
  cases n with
  | zero =>
    simp only [short] at *
    exact cmp _ (by split <;> norm_num) hx
  | succ n =>
    simp only [short] at *
    exact fun y hy h => cmp y hy fun j => hx j y hy h

variable [Fintype S] (o : S) {s d : ℝ}
def fee (s H : ℝ) (i : S) (z : ℝ) := exp (s*(H+z-D.pot o i))

theorem price {H : ℝ} (hH : ∀ i, D.pot o i ≤ H) (hs : 0 < s) (hd : 0 < d)
    (hu : ∀ i m, D.test o r i m s ≤ d)
    (n : ℕ) (i : S) (z x : ℝ) (hx : D.short r n i z x) :
    x ≤ D.fee o s H i z * d^n := by
  induction n generalizing i z x with
  | zero =>
    rw [short] at hx
    rw [pow_zero,mul_one,fee]
    refine hx.trans ?_
    split
    · exact one_le_exp_iff.mpr (mul_nonneg hs.le (by linarith [hH i]))
    exact (exp_pos _).le
  | succ n ih =>
    rw [short] at hx
    apply hx
    · unfold fee; positivity
    intro m w hw
    let B := D.fee o s H i z * d^n
    have hp : 0 ≤ B := by unfold B fee; positivity
    calc
      _ ≤ ∑ a, D.p i m a * (exp (s * D.coef o r i m a) * B) := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (D.nn _ _ _)
        refine (ih _ _ _ (hw a)).trans_eq ?_
        unfold B fee coef
        rw [←mul_assoc,←exp_add]
        congr 2
        ring
      _ = D.test o r i m s * B := by simp only [test,sum_mul,mul_assoc]
      _ ≤ d * B := mul_le_mul_of_nonneg_right (hu i m) hp
      _ = _ := by unfold B; ring

theorem deviation [Fintype M] (hr : r < D.Q.mean o (D.Q.row D.J)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ d < 1 ∧
    ∀ n i x, D.short r n i 0 x → x ≤ C*d^n := by
  obtain ⟨s,d,hs,hd,hd',hu⟩ := D.uniform o hr
  letI : Nonempty S := ⟨o⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (D.pot o)
  obtain ⟨k,hk⟩ := Finite.exists_max fun i => D.fee o s (D.pot o j) i 0
  refine ⟨D.fee o s (D.pot o j) k 0,d,exp_pos _,hd,hd',fun n i x hx => (D.price o hj hs hd hu n i 0 x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hk i) (pow_nonneg hd.le _)

end RenewableSelfRevision.Supply.Options
