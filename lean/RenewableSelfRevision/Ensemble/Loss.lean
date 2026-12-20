import RenewableSelfRevision.Ensemble.Grip
import RenewableSelfRevision.Hardware.Fraction

open Real Set MeasureTheory RenewableSelfRevision.Formation Filter Topology
noncomputable section
namespace RenewableSelfRevision.Ensemble

def layers (L b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => b*layers L b n + L^n

theorem layers_sum (L b : ℝ) (n : ℕ) :
    layers L b n = ∑ j ∈ Finset.range n, L^j*b^(n-1-j) := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    rw [layers,ih,Finset.sum_range_succ,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        have h := Finset.mem_range.mp hj
        rw [show n+1-1-j = n-1-j+1 by omega,pow_succ',mul_left_comm]
    simp

theorem layers_exact (L b : ℝ) (n : ℕ) :
    (L-b)*layers L b n = L^n-b^n := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    rw [layers,pow_succ,pow_succ]
    linarith [congrArg (fun x => b*x) ih]

theorem layers_equal (b : ℝ) (n : ℕ) :
    layers b b n = n*b^(n-1) := by
  rw [layers_sum]
  have hh (j : ℕ) (hj : j ∈ Finset.range n) : b^j*b^(n-1-j) = b^(n-1) := by
    have := Finset.mem_range.mp hj
    rw [←pow_add,show j+(n-1-j) = n-1 by omega]
  rw [Finset.sum_congr rfl hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem layers_bound {b L : ℝ} (hb : 0 ≤ b) (hL : b < L) (n : ℕ) :
    layers L b n ≤ (L-b)⁻¹*L^n := by
  rw [←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hL),mul_comm,layers_exact]
  exact sub_le_self _ (pow_nonneg hb n)

/-- Disablement is permanent. A last-round serviced disablement is
credited, and the next step from such a state only has passive service. -/
theorem exits {R b : ℝ} (hb : 0 ≤ b) (hr : b < R)
    (active disabled : ℕ → ℝ) (ha : active 0 ≤ 1) (hd : disabled 0 ≤ 0)
    (h : ∀ i, active (i+1) ≤ R*active i)
    (hw : ∀ i, disabled (i+1) ≤ b*disabled i+active i) (n : ℕ) :
    active n ≤ R^n ∧ disabled n ≤ layers R b n ∧
    active n + disabled n ≤ (1+(R-b)⁻¹)*R^n := by
  have he : active n ≤ R^n ∧ disabled n ≤ layers R b n := by
    induction n with
    | zero => simp [layers,ha,hd]
    | succ n ih =>
      rw [pow_succ',layers]
      exact ⟨(h n).trans (mul_le_mul_of_nonneg_left ih.1 (hb.trans hr.le)),
        (hw n).trans (add_le_add (mul_le_mul_of_nonneg_left ih.2 hb) ih.1)⟩
  rw [add_mul,one_mul]
  exact ⟨he.1,he.2,add_le_add he.1 (he.2.trans (layers_bound hb hr n))⟩

namespace Grip

def ceiling (B D σ : ℝ) := B+(D-B)*σ

theorem preserving {a t r B D σ : ℝ} (hs : σ ∈ Icc (0:ℝ) 1) (ha : a ≤ B)
    (ht : a+t ≤ D) (hr : r ≤ a+σ*t) : r ≤ ceiling B D σ := by
  unfold ceiling
  linarith [mul_le_mul_of_nonneg_left ht hs.1,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2)]

theorem horizon {L R b p : ℝ} (hb : 0 ≤ b) (hr : b < R) (hl : R < L) (hp : 0 < p) (n : ℕ) :
    log ((1+(R-b)⁻¹)/p)/log (L/R) < n ↔ (1+(R-b)⁻¹)*R^n < p*L^n := by
  have hr' := hb.trans_lt hr
  have hd := sub_pos.mpr hr
  have hl' := hr'.trans hl
  have he : 0 < (1+(R-b)⁻¹)/p := by positivity
  rw [div_lt_iff₀ (log_pos ((one_lt_div hr').mpr hl)),←log_pow,
    log_lt_log_iff he (by positivity),div_pow,div_lt_div_iff₀ hp (by positivity),mul_comm (L^n)]

theorem dominates {L R b p : ℝ} (hb : 0 ≤ b) (hr : b < R)
    (hl : R < L) (hp : 0 < p) (active disabled : ℕ → ℝ)
    (ha : active 0 ≤ 1) (hd : disabled 0 ≤ 0)
    (h : ∀ i, active (i+1) ≤ R*active i)
    (hw : ∀ i, disabled (i+1) ≤ b*disabled i+active i)
    {n : ℕ} (hn : log ((1+(R-b)⁻¹)/p)/log (L/R) < n) :
    active n + disabled n < p*L^n :=
  (exits hb hr active disabled ha hd h hw n).2.2.trans_lt ((horizon hb hr hl hp _).mp hn)

end Grip
end RenewableSelfRevision.Ensemble
