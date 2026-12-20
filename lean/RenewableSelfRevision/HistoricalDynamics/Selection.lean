import RenewableSelfRevision.HistoricalDynamics.Information
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Filter Topology

/-- Count correct hidden labels for any fixed observed diagnostic and
randomized action vector. Addition by the observed value is bijective. -/
theorem diagnostic {S : Type*} [AddGroup S] [Fintype S] (p : S → ℝ)
    (hp : ∑ i, p i = 1) (a : S) :
    (∑ i, p (a + i)) = 1 ∧ (∑ i, p (i + a)) = 1 :=
  ⟨(Equiv.sum_comp (Equiv.addLeft a) p).trans hp, (Equiv.sum_comp (Equiv.addRight a) p).trans hp⟩

theorem focal {S : Type*} [Fintype S] [DecidableEq S] (i j k : S) :
    (∑ σ : Equiv.Perm S, if σ i = j then (1:ℝ) else 0) =
    ∑ σ : Equiv.Perm S, if σ i = k then (1:ℝ) else 0 := by
  let e : Equiv.Perm (Equiv.Perm S) :=
    { toFun := fun σ => σ.trans (Equiv.swap j k)
      invFun := fun σ => σ.trans (Equiv.swap j k)
      left_inv := by intro σ; ext a; simp
      right_inv := by intro σ; ext a; simp }
  rw [← Equiv.sum_comp e (fun σ => if σ i = k then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  have hh : e σ i = k ↔ σ i = j := by
    change Equiv.swap j k (σ i) = k ↔ _
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    simp
  simp only [hh]

theorem focalCount {S : Type*} [Fintype S] [DecidableEq S] (i j : S) :
    (Fintype.card S : ℝ) * (∑ σ : Equiv.Perm S, if σ i = j then (1:ℝ) else 0) =
    Fintype.card (Equiv.Perm S) := by
  calc
    _ = ∑ _k : S, ∑ σ : Equiv.Perm S, if σ i = j then (1:ℝ) else 0 := by simp
    _ = ∑ k : S, ∑ σ : Equiv.Perm S, if σ i = k then (1:ℝ) else 0 := by
      exact Finset.sum_congr rfl (fun k _ => focal i j k)
    _ = _ := by rw [Finset.sum_comm]; simp

theorem iterated {r : ℝ} (hr : 0 ≤ r) {p : ℕ → ℝ}
    (h : ∀ i, p (i+1) ≤ p i * r) (n : ℕ) : p n ≤ p 0 * r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_right ih hr)

theorem selection {w r : ℝ} (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ r)
    {p : ℕ → ℝ} (h0 : p 0 = 1) (hn : ∀ n, 0 ≤ p n)
    (h : ∀ i, p (i+1) ≤ p i * r) (n : ℕ) :
    w / (w + (1-w)*r^n) ≤ w / (w + (1-w)*p n) := by
  have hh := iterated hr h n
  rw [h0, one_mul] at hh
  exact div_le_div_of_nonneg_left hw.le
    (add_pos_of_pos_of_nonneg hw (mul_nonneg (sub_nonneg.mpr hu) (hn n)))
    (add_le_add_left (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)) _)

theorem selectionLimit {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r) (h : r < 1) :
    Tendsto (fun n : ℕ => w / (w + (1-w)*r^n)) atTop (𝓝 1) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hr h
  have hi := (tendsto_const_nhds (x := w)).div
    (tendsto_const_nhds.add (hh.const_mul (1-w))) (show w+(1-w)*0 ≠ 0 by simpa using hw.ne')
  simpa [hw.ne'] using hi

end RenewableSelfRevision.HistoricalDynamics
