import RenewableSelfRevision.Reversal.Support

noncomputable section
namespace RenewableSelfRevision.Reversal
open Filter Finset Real Markov Markov.Law Perron Perron.Block
open scoped Classical

theorem scalar_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x ↔ 0 < y) :
    x-y ≤ x*log (x/y) ∧ (x*log (x/y) = x-y ↔ x = y) := by
  by_cases hh : x = y
  · subst y
    by_cases h : x = 0
    · simp [h]
    simp [div_self h]
  have hp : 0 < x := by
    by_contra h
    exact hh ((hx.antisymm (le_of_not_gt h)).symm.trans (hy.antisymm (le_of_not_gt (mt hs.mpr h))))
  have hq := hs.mp hp
  have he := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hq hp)
    (fun h => hh ((div_eq_one_iff_eq hp.ne').mp h).symm)) hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',log_div hq.ne' hp.ne'] at he
  rw [log_div hp.ne' hq.ne']
  exact ⟨by linarith, by simp [hh,show x * (log x - log y) ≠ x-y by linarith]⟩

variable {I : Type*} [Fintype I] {x y : I → ℝ}

theorem gap (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, 0 < x i ↔ 0 < y i) (ht : ∑ i, x i = ∑ i, y i) :
    0 ≤ ∑ i, x i*log (x i/y i) ∧ ((∑ i, x i*log (x i/y i)) = 0 ↔ x = y) := by
  have he (i : I) := scalar_gap (hx i) (hy i) (hs i)
  have hz : ∑ i, (x i-y i) = 0 := by rw [sum_sub_distrib,ht,sub_self]
  constructor
  · exact hz.symm.trans_le (sum_le_sum fun i _ => (he i).1)
  rw [← hz, eq_comm, sum_eq_sum_iff_of_le (fun i _ => (he i).1)]
  simp [funext_iff,fun i => (eq_comm.trans (he i).2 : x i-y i = _ ↔ _)]

/-- The gap in one aggregated cell is exactly its forward mass times
the relative entropy of the conditional laws inside it. -/
theorem hidden {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, 0 < x i ↔ 0 < y i) (hu : ∑ i, x i = 1) (hv : ∑ i, y i = 1) :
    let a := ∑ i, p*x i*log ((p*x i)/(q*y i))
    a - p*log (p/q) = p * ∑ i, x i*log (x i/y i) ∧
    p*log (p/q) ≤ a ∧ (a = p*log (p/q) ↔ x = y) := by
  intro a
  obtain ⟨hl,he⟩ := gap hx hy hs (hu.trans hv.symm)
  have ha : a - p*log (p/q) = p * ∑ i, x i*log (x i/y i) := by
    have hc : p*log (p/q) = ∑ i, p*x i*log (p/q) := by rw [← sum_mul,← mul_sum,hu,mul_one]
    rw [hc,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < x i
    · rw [mul_div_mul_comm,log_mul (div_pos hp hq).ne' (div_pos hi ((hs i).mp hi)).ne']
      ring
    simp [le_antisymm (le_of_not_gt hi) (hx i)]
  refine ⟨ha,by linarith [mul_nonneg hp.le hl],?_⟩
  rw [← sub_eq_zero,ha,mul_eq_zero,or_iff_right hp.ne',he]

end RenewableSelfRevision.Reversal
