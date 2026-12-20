import RenewableSelfRevision.Missed.Rate
import RenewableSelfRevision.Markov.Drift

/-! No change in labels or modes is ruled out beyond the specified
gain on the inherited line. A Poisson potential suffices. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

variable (Y : S → A → ℝ) [Fintype S] (o : S)

theorem moment (h : Q.center o (Q.row Y) < 0)
    (hp : p < 1) (D : ℝ) :
    ∃ s d : ℝ, 0 < s ∧ 0 < d ∧
      (∀ i, (∑ a, Q.p i a * exp (s * Q.correct o Y i a)) ≤ exp (-d)) ∧
      (∀ i a, p*exp (s*D) ≤ exp (s*Q.correct o Y i a)) := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i a, p*exp (s*D) < exp (s*Q.correct o Y i a) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    exact (continuous_const.mul (continuous_id.mul continuous_const).rexp).continuousAt.eventually_lt
      (continuous_id.mul continuous_const).rexp.continuousAt (by simpa using hp)
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨M,_,hh⟩ := finite_bound (fun ia : S × A => Q.correct o Y ia.1 ia.2)
  let K := max M (2/ε)
  have hk : 0 < K := lt_max_of_lt_right (by positivity)
  obtain ⟨s,hs,hb,hl⟩ := choose_step hk h
  have hs' : s < ε := by
    have hu := (mul_le_mul_of_nonneg_left (le_max_right M (2/ε)) hs.le).trans hb
    field_simp at hu
    linarith
  refine ⟨s,-(s*Q.center o (Q.row Y) + (s*K)^2),hs,neg_pos.mpr hl,?_,
    fun i a => (hδ (by simpa [Real.dist_eq,abs_of_pos hs] using hs' : dist s 0 < ε) i a).le⟩
  intro i
  rw [neg_neg]
  let Z := Q.correct o Y
  have hz : ∑ a, Q.p i a * Z i a = Q.center o (Q.row Y) := Q.correct_row o Y i
  calc
    _ ≤ ∑ a, Q.p i a * ((1+(s*K)^2)+s*Z i a) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nn _ _)
      have hd : |s*Z i a| ≤ s*K := by
        rw [abs_mul,abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left ((hh (i,a)).trans (le_max_left _ _)) hs.le
      have hv := (abs_le.mp (abs_exp_sub_one_sub_id_le (hd.trans hb))).2
      have hw := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at hw
      change exp (s*Z i a) ≤ _
      linarith
    _ = s*Q.center o (Q.row Y) + (s*K)^2 + 1 := by
      simp_rw [mul_add,mul_left_comm (Q.p i _) s,sum_add_distrib,← sum_mul,← mul_sum,Q.total,hz]
      ring
    _ ≤ _ := add_one_le_exp _

end RenewableSelfRevision.Missed
