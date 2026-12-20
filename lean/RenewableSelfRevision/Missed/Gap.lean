import RenewableSelfRevision.Soft.Repeat
import RenewableSelfRevision.Perron.Blocks

/-! Any reference word which cannot be realised without a discount
must pay it at least once. This is a finite-horizon comparison,
valid for nonstationary choices and branches with a common prefix. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

def bill (p β r : ℝ) (d : Bool) := discount p d * exp (β*r)

structure Test (p β q : ℝ) (F : S → X → List A → Prop) : Prop where
  start : ∀ i x, F i x []
  bounded : ∀ i x a j y r d, R i x a j y r d → bill p β r d ∈ Set.Icc (0:ℝ) 1
  same : ∀ i x a j y r d, R i x a j y r d → q < bill p β r d →
    j = Q.dest i a ∧ ∀ w, F j y w → F i x (a::w)

variable {Q R} {F : S → X → List A → Prop}

theorem one (ht : Test Q R p β q F) (n : ℕ) : dominates Q R p β n 1 := by
  induction n with
  | zero => exact dominates.zero
  | succ n ih =>
    intro i x v hv
    rw [valid] at hv
    have hh := hv (fun _ => 1) (fun _ => zero_le_one)
    rw [← sum_mul,Q.total,one_mul] at hh
    apply hh
    intro a j y r d w ha hw
    obtain ⟨hl,hu⟩ := ht.bounded _ _ _ _ _ _ _ ha
    exact (mul_le_of_le_one_right hl (ih _ _ _ hw)).trans hu

theorem gap (ht : Test Q R p β q F) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : valid Q R p β n i x u) :
    u ≤ q + (1-q)*Q.probability n i (F i x) := by
  induction n generalizing i x u with
  | zero =>
    rw [valid] at hu
    simpa [probability,expect_zero,ht.start] using hu
  | succ n ih =>
    rw [valid] at hu
    let P := fun a => Q.probability n (Q.dest i a) (fun w => F i x (a::w))
    have hn (a) : 0 ≤ P a := Perron.probability_nonneg _ _ _ _
    have hl := sub_nonneg.mpr hq'
    calc
      _ ≤ ∑ a, Q.p i a * (q+(1-q)*P a) := by
        apply hu _ (fun a => add_nonneg hq (mul_nonneg hl (hn a)))
        intro a j y r d w ha hw
        obtain ⟨h0,h1⟩ := ht.bounded _ _ _ _ _ _ _ ha
        rcases le_or_gt (bill p β r d) q with h|h
        · exact ((mul_le_of_le_one_right h0 (one ht n j y w hw)).trans h).trans
            (le_add_of_nonneg_right (mul_nonneg hl (hn a)))
        obtain ⟨hj,he⟩ := ht.same _ _ _ _ _ _ _ ha h
        have hP : Q.probability n j (F j y) ≤ P a := by
          unfold P
          rw [← hj]
          exact Q.probability_mono (fun w _ => he w)
        refine (mul_le_mul_of_nonneg_left ((ih hw).trans (add_le_add_left
          (mul_le_mul_of_nonneg_left hP hl) q)) h0).trans ?_
        exact mul_le_of_le_one_left (add_nonneg hq (mul_nonneg hl (hn a))) h1
      _ = _ := by
        have he : Q.probability (n+1) i (F i x) = ∑ a, Q.p i a * P a := by
          rw [probability,expect_succ]
          rfl
        simp_rw [mul_add,mul_left_comm (Q.p i _) (1-q),sum_add_distrib,← sum_mul,
          ← mul_sum,Q.total,one_mul,he]

end RenewableSelfRevision.Missed
