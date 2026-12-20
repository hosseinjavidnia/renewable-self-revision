import RenewableSelfRevision.HistoricalFormation.Recovery

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open Finset Filter Topology HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {P : S → S → ℝ} {u : S → ℝ}
  {A B N : Finset S} {k : S → ℕ} {K : ℕ} {e c : ℝ}

/-- A contains all recovery states. B contains the states with the
stronger completion guarantee. N is the set of wait states. -/
structure Regions (P : S → S → ℝ) (u : S → ℝ)
    (A B N : Finset S) (k : S → ℕ) (K : ℕ) (e c : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  lo : ∀ i, 0 ≤ u i
  hi : ∀ i, u i ≤ 1
  rank : ∀ i,k i ≤ K
  active : N.Nonempty
  landing : ∀ i ∈ A, k i = 0 → i ∈ N ∨ u i = 1
  direct : ∀ i ∈ B, k i = 0 → u i = 1
  advance : ∀ D ∈ ({A,B} : Finset (Finset S)), ∀ i ∈ D, 0 < k i →
    mean P u i=u i ∧ 1-e ≤ weight P i (D.filter (fun y => k y < k i))
  waiting : ∀ i ∈ N, mean P u i=u i ∧ (∑ j,P i j)=1 ∧ c ≤ weight P i B ∧
    ∀ j, P i j ≠ 0 → j ∈ A

namespace Regions

theorem recovery (h : Regions P u A B N k K e c) (he : 0 ≤ e)
    (hc : 0 < c) (i : S) (hi : i ∈ A) :
    1-((K:ℝ)*e)/c-(K:ℝ)*e ≤ u i := by
  obtain ⟨x,hx,hmin⟩ := N.exists_min_image u h.active
  have ha (j : S) (hj : j ∈ A) : u x - K*e ≤ u j := by
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h.rank j)) he) _)
      (ranks P u h.nn h.lo ?_ (h.hi x) he (h.advance A (by simp)) j hj)
    intro z hz h0
    rcases h.landing z hz h0 with hw|hw
    · exact hmin _ hw
    · exact hw.symm ▸ h.hi x
  have hb (j : S) (hj : j ∈ B) : 1 - K*e ≤ u j := by
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h.rank j)) he) _)
      (ranks P u h.nn h.lo ?_ le_rfl he (h.advance B (by simp)) j hj)
    exact fun z hz h0 => (h.direct z hz h0).ge
  obtain ⟨hm,ht,hp,hd⟩ := h.waiting x hx
  apply retries (h.hi x) hc hp _ (ha i hi)
  have heq : (∑ j,(P x j * (u x-K*e) + if j ∈ B then P x j * (1-u x) else 0)) =
      weight P x B * (1-K*e) + (1-weight P x B) * (u x-K*e) := by
    rw [sum_add_distrib,←sum_mul,ht,←sum_filter,filter_mem_eq_inter,
      univ_inter,←sum_mul,weight]
    ring
  rw [←heq]
  apply le_trans _ hm.le
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ B
  · rw [if_pos hj,←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hb j hj]) (h.nn _ _)
  rw [if_neg hj,add_zero]
  by_cases hz : P x j = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (ha j (hd j hz)) (h.nn _ _)

theorem limit {Q : ℕ → S → S → ℝ} {v : ℕ → S → ℝ} {r : ℕ → ℝ}
    (h : ∀ n, Regions (Q n) (v n) A B N k K (r n) c) (hc : 0 < c)
    (he : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0)) (i : S) (hi : i ∈ A) :
    Tendsto (fun n => v n i) atTop (𝓝 1) := by
  have hw : Tendsto (fun n => K * r n) atTop (𝓝 0) := by
    simpa using hr.const_mul (K:ℝ)
  exact reliable (c:=c) hw (Eventually.of_forall fun n => (h n).recovery (he n) hc i hi)
    (fun n => (h n).hi i)

end Regions
end RenewableSelfRevision.HistoricalFamilyAudit
