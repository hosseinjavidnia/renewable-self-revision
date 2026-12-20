import RenewableSelfRevision.Report.Binomial

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

def step (d q x : ℤ) := q + (x-q)/d

theorem step_mono {d q r x y : ℤ} (hd : 0 < d) (hq : q ≤ r) (hx : x ≤ y) :
    step d q x ≤ step d r y := by
  have he (v b : ℤ) : step d v b = (b-v + v*d)/d := by
    rw [Int.add_mul_ediv_right _ _ hd.ne',step,add_comm]
  rw [he,he]
  apply Int.ediv_le_ediv hd
  nlinarith [show 1 ≤ d from hd]

theorem step_trapped {d q x a b : ℤ} (hd : 0 < d)
    (hq : a ≤ q ∧ q ≤ b) (hx : a ≤ x ∧ x ≤ b) :
    a ≤ step d q x ∧ step d q x ≤ b := by
  constructor
  · simpa [step] using step_mono hd hq.1 hx.1
  simpa [step] using step_mono hd hq.2 hx.2

theorem update_range {Q x y : ℤ} (hq : 0 ≤ Q)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    -2*Q ≤ (x-y)*Q-Q/256 ∧ (x-y)*Q-Q/256 ≤ 2*Q := by
  have hl : -1*Q ≤ (x-y)*Q := mul_le_mul_of_nonneg_right (by omega) hq
  have hu : (x-y)*Q ≤ 1*Q := mul_le_mul_of_nonneg_right (by omega) hq
  omega

theorem trace_mono {d a b : ℤ} (hd : 0 < d) (hab : a ≤ b) (xs : List ℤ) :
    xs.foldl (step d) a ≤ xs.foldl (step d) b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih => exact ih (step_mono hd hab le_rfl)

theorem trace_trapped {d a b q : ℤ} (hd : 0 < d)
    (hq : a ≤ q ∧ q ≤ b) {xs : List ℤ} (hx : ∀ i ∈ xs, a ≤ i ∧ i ≤ b) :
    a ≤ xs.foldl (step d) q ∧ xs.foldl (step d) q ≤ b := by
  induction xs generalizing q with
  | nil => exact hq
  | cons x xs ih =>
    exact ih (step_trapped hd hq (hx x (by simp))) (fun i hi => hx i (by simp [hi]))

theorem coalesced {d a b q : ℤ} (hd : 0 < d)
    (hq : a ≤ q ∧ q ≤ b) {earlier : List ℤ} (hx : ∀ i ∈ earlier, a ≤ i ∧ i ≤ b)
    {suffix : List ℤ} (he : suffix.foldl (step d) a = suffix.foldl (step d) b) :
    (earlier++suffix).foldl (step d) q = suffix.foldl (step d) a := by
  rw [List.foldl_append]
  have h := trace_trapped hd hq hx
  exact le_antisymm ((trace_mono hd h.2 suffix).trans_eq he.symm) (trace_mono hd h.1 suffix)

theorem remove_one {n u : ℕ} (h : u ≤ n) :
    ((u+1:ℕ):ℝ)/(n+1)*(n.choose u : ℝ)⁻¹ = ((n+1).choose (u+1):ℝ)⁻¹ := by
  have hp := Nat.choose_pos h
  have hq := Nat.choose_pos (Nat.succ_le_succ h)
  have hc : ((n+1).choose (u+1):ℝ)*((u:ℝ)+1) = ((n:ℝ)+1)*n.choose u := by
    exact_mod_cast (Nat.succ_mul_choose_eq n u).symm
  push_cast
  field_simp
  linarith

theorem remove_zero {n u : ℕ} (h : u ≤ n) :
    (((n:ℝ)+1-u)/(n+1))*(n.choose u : ℝ)⁻¹ = ((n+1).choose u:ℝ)⁻¹ := by
  have hp := Nat.choose_pos h
  have hq := Nat.choose_pos (show u ≤ n+1 by omega)
  have hc : ((n+1).choose u:ℝ)*((n:ℝ)+1-u) = n.choose u * ((n:ℝ)+1) := by
    rw [← Nat.cast_add_one,← Nat.cast_sub (show u ≤ n+1 by omega)]
    exact_mod_cast (Nat.choose_mul_succ_eq n u).symm
  field_simp
  linarith

end RenewableSelfRevision.Report

