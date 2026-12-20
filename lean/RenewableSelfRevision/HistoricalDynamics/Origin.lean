import RenewableSelfRevision.HistoricalDynamics.Entrance
import RenewableSelfRevision.Hardware.Traversal

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Hardware.Bearing Response Real Set

theorem erlangPositive {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (n : ℕ) :
    0 < traverse k (n+1) t := by
  rw [erlang,sub_pos,← cdf_zero n]
  exact cdf_strict (Nat.succ_pos n) (le_refl (0:ℝ)) (mul_pos hk ht).le (mul_pos hk ht)

theorem contactTime {α t u m : ℝ} (h : 0 < α)
    (renew : m = t + (1+α+α^2)*u + (1-α^3)*m) :
    m = (t + (1+α+α^2)*u)/α^3 := by
  apply (eq_div_iff (by positivity : α^3 ≠ 0)).2
  linarith

theorem contactGate (θ z : Bool) :
    let route := fun s : Bool => xor s z
    let pred := fun a => decide (a = xor θ z)
    pred (route θ) = true ∧ pred (route (!θ)) = false ∧
    pred (!(route θ)) = false := by cases θ <;> cases z <;> decide

theorem hybridStep {s f p d v : ℝ} (hs : p ≤ s) (hf : f ≤ d) (hv : v ∈ Icc (0:ℝ) 1) :
    p + (1-p-d)*v ≤ s + (1-s-f)*v := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hv.2),
    mul_nonneg (sub_nonneg.mpr hf) hv.1]

theorem hybridBound {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (hu : p + d ≤ 1)
    {v : ℕ → ℝ} (h0 : 0 ≤ v 0)
    (h : ∀ i, p + (1-p-d)*v i ≤ v (i+1)) (n : ℕ) :
    p/(p+d) * (1-(1-p-d)^n) ≤ v n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    refine le_trans ?_ (h n)
    have h' := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-p-d by linarith)
    refine le_trans ?_ (add_le_add_left h' p)
    have he : 0 < p + d := by positivity
    rw [pow_succ]
    apply le_of_eq
    field_simp
    ring

end RenewableSelfRevision.HistoricalDynamics
