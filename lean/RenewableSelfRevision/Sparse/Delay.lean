import RenewableSelfRevision.Sparse.Response

/-! No finite-support assumption on the random recovery time.
The convergent probe correction itself proves finite expectation. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {Q H : Matrix S S ℝ} {μ : S → ℝ} {ν : ℕ → ℝ}

theorem delay (h : Mixing Q μ) (ha : isolated H μ = 1)
    (hn : ∀ i, 0 ≤ ν i) (hs : HasSum ν 1)
    (hb : ∀ k, paired Q H μ k = ∑ n ∈ range (k+1), ν n) :
    HasSum (fun n => ν n * n) (correction Q H μ) := by
  let f := fun k n : ℕ => if k < n then ν n else 0
  have hf (k n : ℕ) : 0 ≤ f k n := by
    unfold f
    split; exact hn _; exact le_rfl
  have hu (k : ℕ) : Summable (f k) := by
    refine Summable.of_norm_bounded hs.summable (fun n => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hf _ _)]
    unfold f
    split; exact le_rfl; exact hn _
  have hh (k : ℕ) : ∑' n, f k n = isolated H μ ^ 2 - paired Q H μ k := by
    have hu' := (hu k).sum_add_tsum_nat_add (k+1)
    rw [show ∑ n ∈ range (k+1), f k n = 0 by
      exact sum_eq_zero fun n hn => if_neg (by rw [mem_range] at hn; omega),zero_add,
      show (fun n => f k (n+(k+1))) = (fun n => ν (n+(k+1))) from
        funext fun _ => if_pos (by omega)] at hu'
    have h' := hs.summable.sum_add_tsum_nat_add (k+1)
    rw [ha,hb,one_pow,←hs.tsum_eq,←hu',←h',add_sub_cancel_left]
  have ht : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hf p.1 p.2)).mpr
      ⟨hu,(h.pairs H).neg.summable.congr fun k => by simpa only [neg_sub] using (hh k).symm⟩
  have he (n : ℕ) : ∑' k, f k n = ν n * n := by
    rw [tsum_eq_sum (s:=range n)]
    · rw [sum_congr rfl (g:=fun _ => ν n) (fun k hk => if_pos (mem_range.mp hk))]
      simp [mul_comm]
    intro k hk
    exact if_neg (fun h => hk (mem_range.mpr h))
  have hv := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr ht).prod
  have hd : Summable (fun n => ν n * n) := hv.congr he
  have hh' : (∑' n, ν n * n) = correction Q H μ := by
    simp only [←he,ht.tsum_comm,hh,correction]
  rw [←hh']
  exact hd.hasSum

theorem delayed_expansion [Nonempty S] (hq : Stochastic Q) (h : Mixing Q μ)
    (ha : isolated H μ = 1) (hn : ∀ i, 0 ≤ ν i) (hs : HasSum ν 1)
    (hb : ∀ k, paired Q H μ k = ∑ n ∈ range (k+1), ν n) :
    (fun p : ℝ => -log (radius (mix Q H p)) - (∑' n, ν n * n)*p^2) =O[𝓝 0]
      (fun p => p^3) := by
  rw [(delay h ha hn hs hb).tsum_eq]
  simpa [prediction,ha] using sparse H hq h

end RenewableSelfRevision.Sparse
