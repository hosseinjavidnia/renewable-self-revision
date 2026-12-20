import RenewableSelfRevision.HistoricalFamilyAudit.Region
import RenewableSelfRevision.HistoricalFamilyAudit.Ranks

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open Finset Filter Topology HistoricalFormation
open scoped Classical

/-- Sufficient certificate using just one word for the common retained
qualification lower bound. -/
theorem certificate {β g d s x : ℝ} (hb : 0 < β) (hg : 0 < g) (hd : 0 < d)
    (hs : x ≤ s) (h : 1 < β*(g+d)/(d*(β+g+d))*x) :
    1 < value β g d s := by
  refine lt_of_lt_of_le h (le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_)
  unfold value
  exact le_of_eq (by ring)

/-- Either scale separation yields the same absolute error allowance.
G is the entire mass of rank-decreasing edges in the region. -/
theorem rows {G U C L : ℝ} (hc : 0 ≤ C) (hl : 0 < L)
    (hU : 0 ≤ U) (h : (L^2 ≤ G ∧ U ≤ C*L) ∨ (L ≤ G ∧ U ≤ C)) :
    1-C/L ≤ G/(G+U) := by
  have hg : 0 < G := by
    rcases h with h|h
    · exact lt_of_lt_of_le (by positivity) h.1
    exact hl.trans_le h.1
  have hi : L*U ≤ C*G := by
    rcases h with h|h
    · exact calc
        _ ≤ L*(C*L) := mul_le_mul_of_nonneg_left h.2 hl.le
        _ = C*(L^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.1 hc
    exact (mul_le_mul h.1 h.2 hU hg.le).trans_eq (mul_comm G C)
  rw [le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,sub_le_iff_le_add',
    ← sub_le_iff_le_add,add_sub_cancel_left,le_div_iff₀ hl]
  nlinarith [mul_nonneg hc hU]

def chance (r d : ℝ) := r/(r+d)
def survival (a b s : ℝ) := max 0 ((a*s+a*b-1)/(a*b*s))

theorem chance_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (d : ℝ) :
    Tendsto (fun n => chance (r n) d) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x:=d)).add_atTop hr).const_div_atTop d
  have hp := hr.eventually (eventually_gt_atTop (-d))
  apply (show Tendsto (fun n => 1-d/(d+r n)) atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ht).congr'
  filter_upwards [hp] with n hn
  have he : 0 < d+r n := by linarith
  rw [chance,add_comm (r n)]
  field_simp
  ring

theorem establishment_limit {a b s h : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hs : Tendsto s atTop (𝓝 1)) (hh : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun n => h n * survival (a n) (b n) (s n)) atTop (𝓝 1) := by
  have hr := (((ha.mul hs).add (ha.mul hb)).sub (tendsto_const_nhds (x:=(1:ℝ)))).div
    ((ha.mul hb).mul hs) (by norm_num)
  simpa [survival,Pi.div_def] using hh.mul ((tendsto_const_nhds (x:=(0:ℝ))).max hr)

theorem joined {S : Type} [Fintype S] {β g L : ℕ → ℝ} {d c C : ℝ}
    {Q : ℕ → S → S → ℝ} {v : ℕ → S → ℝ} {A B N : Finset S} {k : S → ℕ} {K : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hl : ∀ n, 0 < L n) (ht : Tendsto L atTop atTop)
    (hβ : Tendsto β atTop atTop) (hg : Tendsto g atTop atTop)
    (r : ∀ n, Regions (Q n) (v n) A B N k K (C/L n) c)
    {i j p : S} (hi : i ∈ A) (hj : j ∈ A) (hp : p ∈ A) :
    Tendsto (fun n => v n p * survival (chance (β n) d) (chance (g n) d)
      (min (v n i) (v n j))) atTop (𝓝 1) := by
  have hr := Regions.limit r hc (fun n => div_nonneg hC (hl n).le) (ht.const_div_atTop C)
  exact establishment_limit (chance_limit hβ d) (chance_limit hg d)
    (by simpa using (hr i hi).min (hr j hj)) (hr p hp)

end RenewableSelfRevision.HistoricalFamilyAudit
