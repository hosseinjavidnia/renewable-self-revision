import RenewableSelfRevision.Supply.Weighted

noncomputable section
namespace RenewableSelfRevision.Supply
open Real Set Filter Topology
open scoped Classical
variable {b v u q : ℝ}

theorem scarce_contact (hb : 0 < b) (hv : b < v) (hu : u ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (k : List Flag → ℕ) (n : ℕ)
    (hk : ∀ w, w.length = n → k w ≤ n) (ε : ℝ) :
    avg u q n (fun w => if (k w:ℝ) ≤ ε*n then b^(n-k w)*v^(k w) else 0) ≤
      (b*exp (ε*log (v/b)))^n := by
  refine le_trans (avg_mono hu.1 hu.2 hq.1 hq.2 ?_)
    (avg_const u q n ((b*exp (ε*log (v/b)))^n)).le
  intro w hw
  split
  next h =>
    have hp : 1 < v/b := (one_lt_div hb).mpr hv
    have hh := mul_le_mul_of_nonneg_right h (log_pos hp).le
    rw [mul_pow,←exp_nat_mul,mul_left_comm,←mul_assoc ε]
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) (pow_nonneg hb.le n)
    rw [exp_nat_mul,exp_log (one_pos.trans hp),div_pow] at he
    refine le_trans ?_ he
    rw [show b^n=b^(n-k w)*b^(k w) from by rw [←pow_add,Nat.sub_add_cancel (hk w hw)]]
    exact le_of_eq (by field_simp)
  positivity

theorem scarce_limit (b v : ℝ) :
    Tendsto (fun ε : ℝ => b*exp (ε*log (v/b))) (𝓝[>] 0) (𝓝 b) := by
  have hh : Continuous (fun ε : ℝ => b*exp (ε*log (v/b))) := by fun_prop
  simpa using hh.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto

end RenewableSelfRevision.Supply
