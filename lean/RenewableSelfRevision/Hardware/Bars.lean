import RenewableSelfRevision.Learning.Calibration
import RenewableSelfRevision.Learning.Precision

open Real Set Filter Topology RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- N counts all marks on the same both-enabled register. A is its
active exposure, including censored dwell. -/
def rates (s L N A : ℝ) :=
  Icc (max 0 ((s*N-L)/((exp s-1)*A))) ((s*N+L)/((1-exp (-s))*A))

variable {s L N A x r : ℝ}

theorem narrow (hs : 0 < s) (hu : s ≤ 1/4) (hn : 0 < N) (hl : L ≤ s^2*N)
    (hr : 0 < r) (ha : r*A ∈ Icc ((1-s)*N) ((1+s)*N)) (hx : x ∈ rates s L N A) :
    |x-r| ≤ 5*s*r := by
  obtain ⟨hlr,hur⟩ := ha
  have hp : 0 < 1-s := by linarith
  have hA := pos_of_mul_pos_right ((mul_pos hp hn).trans_le hlr) hr.le
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have he' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  obtain ⟨hlx,hux⟩ := hx
  obtain ⟨h0,hlx⟩ := max_le_iff.mp hlx
  rw [div_le_iff₀ (mul_pos he hA)] at hlx
  rw [le_div_iff₀ (mul_pos he' hA)] at hux
  have he1 : (1-s) * (exp s - 1) ≤ s := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_pos s).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    linarith
  have he2 : s ≤ (1+s) * (1-exp (-s)) := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp s) (exp_pos (-s)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    linarith
  have lo : (1-s)^2*N ≤ x*A := by
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ = (1-s)*(s*N - s^2*N) := by ring
      _ ≤ (1-s)*(s*N - L) := by gcongr
      _ ≤ (1-s)*(x*((exp s-1)*A)) := by gcongr
      _ = ((1-s)*(exp s-1))*(x*A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he1 (by positivity)
  have hi : x*A ≤ (1+s)^2*N := by
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ ≤ ((1+s)*(1-exp (-s)))*(x*A) := mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = (1+s)*(x*((1-exp (-s))*A)) := by ring
      _ ≤ (1+s)*(s*N + L) := by gcongr
      _ ≤ (1+s)*(s*N + s^2*N) := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor
  · have hh : r*A - x*A ≤ 5*s * (r*A) := by
      calc
        _ ≤ (1+s)*N - (1-s)^2*N := sub_le_sub hur lo
        _ = ((1+s)-(1-s)^2)*N := by ring
        _ ≤ (5*s*(1-s))*N := mul_le_mul_of_nonneg_right (by nlinarith) hn.le
        _ ≤ _ := by rw [mul_assoc]; gcongr
    apply (mul_le_mul_iff_left₀ hA).mp
    linarith
  have hh : x*A - r*A ≤ 5*s * (r*A) := by
    calc
      _ ≤ (1+s)^2*N - (1-s)*N := sub_le_sub hi hlr
      _ = ((1+s)^2-(1-s))*N := by ring
      _ ≤ (5*s*(1-s))*N := mul_le_mul_of_nonneg_right (by nlinarith) hn.le
      _ ≤ _ := by rw [mul_assoc]; gcongr
  apply (mul_le_mul_iff_left₀ hA).mp
  linarith

theorem included (hs : 0 < s) (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L) :
    r ∈ rates s L N (N / r) := by
  have e := common_rate_iff (k := r) (b := 0) (s := s) (M := N) (L := L) (div_pos hn hr)
  rw [add_zero,mul_div_cancel₀ _ hr.ne',invert hs hn.le] at e
  apply e.mp
  constructor
  · linarith [mul_le_mul_of_nonneg_right (add_one_le_exp s) hn.le]
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) hn.le]

theorem product {q p ε δ : ℝ} (hx : |x-r| ≤ ε) (hq : |q-p| ≤ δ)
    (hr : 0 ≤ r) (hu : q ∈ Icc (0:ℝ) 1) :
    |x*q-r*p| ≤ ε + r*δ := by
  rw [show x*q-r*p = (x-r)*q + r*(q-p) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans hx
  rw [abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hq hr

end RenewableSelfRevision.Hardware

