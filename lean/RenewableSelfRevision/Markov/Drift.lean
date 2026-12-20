import RenewableSelfRevision.Markov.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
For a strictly negative stationary mean, the required exponential control
can be obtained directly by the Poisson correction. There is no need to
suppose that every state separately has negative drift.
-/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Real Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) {Y : S → A → ℝ}

theorem finite_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ K, 0 < K ∧ ∀ i, |f i| ≤ K := by
  refine ⟨(∑ i, |f i|) + 1,add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one,fun i => ?_⟩
  exact le_trans (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_univ i))
    (le_add_of_nonneg_right zero_le_one)

theorem choose_step {K μ : ℝ} (hK : 0 < K) (hμ : μ < 0) :
    ∃ s : ℝ, 0 < s ∧ s*K ≤ 1 ∧ s*μ + (s*K)^2 < 0 := by
  let s := min (1/K) (-μ / (2*K^2))
  have hs : 0 < s := lt_min (by positivity) (div_pos (neg_pos.mpr hμ) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < 2*K^2)).mp (min_le_right (1/K) (-μ / (2*K^2)))
  have hb : s*(2*K^2) ≤ -μ := he
  refine ⟨s,hs,(le_div_iff₀ hK).mp (min_le_left _ _),?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hb hs.le,mul_neg_of_pos_of_neg hs hμ]

theorem discounted_iterate {s d : ℝ}
    (h : ∀ i, (∑ a, Q.p i a * exp (s*Y i a)) ≤ exp (-d))
    (n : ℕ) (i : S) :
    Q.expect n i (fun v => exp (s*Q.accumulated Y i v)) ≤ exp (-d*n) := by
  induction n generalizing i with
  | zero => simp [expect_zero,accumulated]
  | succ n ih =>
    rw [expect_succ]
    calc
      _ ≤ ∑ a, Q.p i a * (exp (s*Y i a) * exp (-d*n)) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nn _ _)
        have h' := mul_le_mul_of_nonneg_left (ih (Q.dest i a)) (exp_pos (s*Y i a)).le
        simp only [accumulated,mul_add,exp_add,expect,smul_eq_mul,mul_sum] at h' ⊢
        simpa only [mul_left_comm (Q.weightPath _ _) (exp (s*Y i a))] using h'
      _ = (∑ a, Q.p i a * exp (s*Y i a)) * exp (-d*n) := by
        rw [sum_mul]
        simp only [mul_assoc]
      _ ≤ exp (-d)*exp (-d*n) := mul_le_mul_of_nonneg_right (h i) (exp_pos _).le
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

variable [Fintype S] (o : S)

theorem discounted_corrected (h : Q.center o (Q.row Y) < 0) :
    ∃ s d : ℝ, 0 < s ∧ 0 < d ∧ ∀ i,
    (∑ a, Q.p i a * exp (s * Q.correct o Y i a)) ≤ exp (-d) := by
  obtain ⟨K,hK,hh⟩ := finite_bound (fun p : S × A => Q.correct o Y p.1 p.2)
  obtain ⟨s,hs,hb,hl⟩ := choose_step hK h
  refine ⟨s,-(s*Q.center o (Q.row Y) + (s*K)^2),hs,neg_pos.mpr hl,fun i => ?_⟩
  rw [neg_neg]
  let M := Q.correct o Y
  have he : ∑ a, Q.p i a * M i a = Q.center o (Q.row Y) := Q.correct_row o Y i
  calc
    _ ≤ ∑ a, Q.p i a * ((1+(s*K)^2)+s*M i a) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nn _ _)
      have hd : |s*M i a| ≤ s*K := by
        rw [abs_mul,abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left (hh (i,a)) hs.le
      have hv := (abs_le.mp (abs_exp_sub_one_sub_id_le (hd.trans hb))).2
      have hw := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at hw
      change exp (s*M i a) ≤ _
      linarith
    _ = s*Q.center o (Q.row Y) + (s*K)^2 + 1 := by
      simp_rw [mul_add,mul_left_comm (Q.p i _) s,sum_add_distrib,← sum_mul,← mul_sum,Q.total,he]
      ring
    _ ≤ _ := add_one_le_exp _

theorem negative_moment (h : Q.center o (Q.row Y) < 0) :
    ∃ s d C : ℝ, 0 < s ∧ 0 < d ∧ 0 < C ∧ ∀ n : ℕ, ∀ i,
      Q.expect n i (fun v => exp (s*Q.accumulated Y i v)) ≤ C * exp (-d*n) := by
  obtain ⟨s,d,hs,hd,hq⟩ := Q.discounted_corrected o h
  obtain ⟨K,hK,hx⟩ := finite_bound (Q.corrector o (Q.row Y))
  let C := exp (s*(2*K))
  refine ⟨s,d,C,hs,hd,exp_pos _,fun n i => ?_⟩
  have g := mul_le_mul_of_nonneg_left (Q.discounted_iterate hq n i) (exp_pos (s*(2*K))).le
  refine le_trans ?_ g
  unfold expect
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  simp only [smul_eq_mul]
  rw [mul_left_comm _ (Q.weightPath i w), ← exp_add,telescope]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Q.weightPath_nn i w)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hx i)).2,
    (abs_le.mp (hx (Q.last i w))).1]) hs.le

end RenewableSelfRevision.Markov.Law
