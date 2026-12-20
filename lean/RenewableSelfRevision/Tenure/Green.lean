import RenewableSelfRevision.Formation.Resolver
import RenewableSelfRevision.Sparse.Growth

/-! Erosion equal to one is allowed. Restrict to actual reachable
states and use finite expected tenure with a positive time column. -/
noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Finset Formation Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ} {ν τ : S → ℝ}

def transient (Q : Matrix S S ℝ) := ∀ i j, Summable (fun n : ℕ => (Q^n) i j)

theorem access_row (hq : NN Q) (hn : 0 ≤ ν) (hp : ∀ i, 0 < τ i)
    {i : S} (hr : active Q ν i) (hs : Summable (fun n : ℕ => payoff ν (Q^n) τ)) :
    ∀ j, Summable (fun n : ℕ => (Q^n) i j) := by
  intro j
  obtain ⟨k,hk,hki⟩ := hr
  obtain ⟨m,hm⟩ := reach_pos hq hki
  let c := ν k * (Q^m) k i * τ j
  have hc : 0 < c := mul_pos (mul_pos hk hm) (hp _)
  have he (n : ℕ) : c*(Q^n) i j ≤ payoff ν (Q^(n+m)) τ := by
    have hu : 0 ≤ τ := fun a => (hp a).le
    rw [add_comm,pow_add,payoff,←mulVec_mulVec]
    have hy := monotone_vec (pow_nn hq n) hu
    rw [mulVec_zero] at hy
    have hz := monotone_vec (pow_nn hq m) hy
    rw [mulVec_zero] at hz
    calc
      _ = ν k*((Q^m) k i*((Q^n) i j*τ j)) := by unfold c; ring
      _ ≤ ν k*((Q^m) k i*((Q^n) *ᵥ τ) i) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        apply mul_le_mul_of_nonneg_left _ hm.le
        exact single_le_sum (f:=fun a => (Q^n) i a * τ a)
          (fun a _ => mul_nonneg (pow_nn hq n i a) (hu a)) (mem_univ j)
      _ ≤ ν k*((Q^m) *ᵥ ((Q^n) *ᵥ τ)) k := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        exact single_le_sum (f:=fun a => (Q^m) k a * ((Q^n) *ᵥ τ) a)
          (fun a _ => mul_nonneg (pow_nn hq m k a) (hy a)) (mem_univ i)
      _ ≤ _ := single_le_sum (f:=fun a => ν a*((Q^m) *ᵥ ((Q^n) *ᵥ τ)) a)
        (fun a _ => mul_nonneg (hn a) (hz a)) (mem_univ k)
  exact Summable.of_nonneg_of_le (fun n => pow_nn hq n i j)
    (fun n => (le_div_iff₀' hc).mpr (he n)) (((summable_nat_add_iff m).mpr hs).div_const c)

theorem transient.series (h : transient Q) (i j : S) :
    HasSum (fun n : ℕ => (Q^n) i j) (visits Q i j) := by
  let H := Matrix.of fun i j => ∑' n : ℕ, (Q^n) i j
  have he : H = 1 + H*Q := by
    ext a b
    have hs : HasSum (fun n : ℕ => (Q^(n+1)) a b) ((H*Q) a b) := by
      simp only [pow_succ,Matrix.mul_apply,H,of_apply]
      exact hasSum_sum fun k _ => (h a k).hasSum.mul_right (Q k b)
    rw [Matrix.add_apply,show H a b = ∑' n : ℕ, (Q^n) a b from rfl,
      (h a b).tsum_eq_zero_add,pow_zero,hs.tsum_eq]
  have hl : H * (1-Q) = 1 := by rw [mul_sub,mul_one]; exact sub_eq_iff_eq_add.mpr he
  rw [visits,Matrix.inv_eq_left_inv hl]
  exact (h i j).hasSum

theorem transient.total (h : transient Q) (ν f : S → ℝ) :
    HasSum (fun n : ℕ => payoff ν (Q^n) f) (payoff ν (visits Q) f) := by
  unfold payoff mulVec dotProduct
  exact hasSum_sum fun i _ => HasSum.mul_left (ν i)
    (hasSum_sum fun j _ => (h.series i j).mul_right (f j))

end RenewableSelfRevision.Tenure
