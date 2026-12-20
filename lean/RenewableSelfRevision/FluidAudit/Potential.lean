import RenewableSelfRevision.FluidAudit.Events
import RenewableSelfRevision.TrialAudit.Drop
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {K n : ℕ} {a b u d r : ℝ}
def potential (r : ℝ) (K n : ℕ) := ∑ j ∈ Finset.range n, r^(min j K)
theorem grow (r : ℝ) (K n : ℕ) :
    potential r K (n+1) = potential r K n + r^(min n K) := Finset.sum_range_succ _ _

theorem lower (hr : 0 < r) (hu : r ≤ 1) (K n : ℕ) :
    n*r^K ≤ potential r K n := by
  simpa using Finset.sum_le_sum (s:=Finset.range n)
    (f:=fun _ => r^K) (g:=fun j => r^(min j K))
    (fun j _ => pow_le_pow_of_le_one hr.le hu (min_le_right j K))

theorem parameters (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ r : ℝ, ∃ K : ℕ, 0 < r ∧ r ≤ 1 ∧ a*r ≤ b/2 ∧ a ≤ b*K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (a/b)
  let r := min 1 (b/(2*(1+a)))
  have hp : 0 < r := lt_min one_pos (by positivity)
  have he : r ≤ b/(2*(1+a)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0 < 2*(1+a))] at he
  refine ⟨r,K,hp,min_le_left _ _,by nlinarith,?_⟩
  rw [div_lt_iff₀ hb,mul_comm] at hK
  exact hK.le

theorem decrease (hb : 0 < b) (hr : 0 < r) (hu : r ≤ 1)
    (hs : a*r ≤ b/2) (hk : a ≤ b*K)
    (h1 : u ≤ a*(n+1)) (h2 : b*(n+1)^2 ≤ d) :
    u*(potential r K (n+2)-potential r K (n+1)) +
    d*(potential r K n-potential r K (n+1)) ≤ -(b/2*r^K) := by
  rw [grow r K (n+1),add_sub_cancel_left,grow r K n,sub_add_cancel_left]
  rw [mul_neg,←sub_eq_add_neg]
  have hw := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le (min (n+1) K))
  have hz := mul_le_mul_of_nonneg_right h2 (pow_nonneg hr.le (min n K))
  apply (sub_le_sub hw hz).trans
  by_cases hn : n < K
  · rw [min_eq_left hn,min_eq_left hn.le,pow_succ]
    have hx : a*((n:ℝ)+1)*r + b/2 ≤ b*((n:ℝ)+1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)+1),
        mul_nonneg hb.le (sq_nonneg (n:ℝ)), mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n)]
    linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hr.le n),
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hu hn.le) hb.le]
  have ht := le_of_not_gt hn
  rw [min_eq_right (ht.trans (Nat.le_succ n)),min_eq_right ht]
  have hx : a*((n:ℝ)+1) + b/2 ≤ b*((n:ℝ)+1)^2 := by
    have hh := hk.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hb.le)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ)+1 by positivity),
      mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n)]
  linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hr.le K)]

end RenewableSelfRevision.FluidAudit
