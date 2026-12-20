import RenewableSelfRevision.Supply.Flags

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset
open scoped Classical
variable {b u q v : ℝ} {M h n : ℕ}

theorem tilt_flag (a : Flag) (q : ℝ) (hr : ideal b u v ≠ 0) :
    flag u q a * (b^(1-offer a)*v^(offer a)) =
      ideal b u v * flag (demand b u v) q a := by
  obtain ⟨f,r⟩ := a
  cases f <;> simp [flag,coin,offer,demand] <;> field_simp
  unfold ideal
  ring_nf

theorem tilt_avg (q : ℝ) (n : ℕ) (f : List Flag → ℝ) (hr : ideal b u v ≠ 0) :
    avg u q n (fun w => b^(n-offers w)*v^(offers w)*f w) =
      ideal b u v ^ n * avg (demand b u v) q n f := by
  induction n generalizing f with
  | zero => simp [avg,offers]
  | succ n ih =>
    rw [avg,avg,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have he (w : List Flag) (hw : w.length = n) :
        b^(n+1-offers (a::w))*v^(offers (a::w))*f (a::w) =
        b^(1-offer a)*v^(offer a) * (b^(n-offers w)*v^(offers w)*f (a::w)) := by
      have hh := offers_le w
      have ht := offer_le a
      rw [offers,show n+1-(offer a + offers w) = (1-offer a)+(n-offers w) by omega,
        pow_add,pow_add]
      ring
    rw [avg_congr u q he,avg_mul,ih (fun w => f (a::w)),←mul_assoc,tilt_flag a q hr,pow_succ]
    ring

theorem paid_weight (hb : b ≠ 0) (hv : v ≠ 0) {j k n : ℕ} (hj : j ≤ k) (hk : k ≤ n) :
    b^(n-j)*v^j = b^(n-k)*v^k * (b/v)^(k-j) := by
  rw [div_pow,show n-j=n-k+(k-j) by omega,pow_add,show v^k=v^j*v^(k-j) by
    rw [←pow_add,Nat.add_sub_of_le hj]]
  field_simp

theorem ideal_served (q : ℝ) (M h n : ℕ) (L : ℕ → ℝ)
    (hb : b ≠ 0) (hv : v ≠ 0) (hr : ideal b u v ≠ 0) :
    served b u q L M h n = ideal b u v ^ n * avg (demand b u v) q n
      (fun w => (b/v)^(offers w-uses M h w) * (L (uses M h w)/v^(uses M h w))) := by
  rw [←tilt_avg _ _ _ hr,served]
  refine avg_congr _ _ fun w hw => ?_
  have h1 := paid_weight hb hv (uses_le (M:=M) h w) ((offers_le _).trans hw.le)
  rw [←mul_assoc,←h1]
  field_simp

theorem ideal_scalar (q : ℝ) (M h n : ℕ)
    (hb : b ≠ 0) (hv : v ≠ 0) (hr : ideal b u v ≠ 0) :
    scalar b u q v M h n = ideal b u v ^ n * avg (demand b u v) q n
      (fun w => (b/v)^(offers w-uses M h w)) := by
  rw [←tilt_avg _ _ _ hr,scalar,served]
  exact avg_congr _ _ fun w hw => paid_weight hb hv
    (uses_le (M:=M) h w) ((offers_le _).trans hw.le)

end RenewableSelfRevision.Supply
