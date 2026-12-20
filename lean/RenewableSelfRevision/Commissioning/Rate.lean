import RenewableSelfRevision.Commissioning.Deployment

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Recovery.Tape.Design
open scoped ENNReal Classical

theorem holding {β T q : ℝ} (ht : 0 < T) (hb : β*T = 0.0005)
    (hq : q ∈ Ioc (exp (-0.0005)) 1) :
    ∃ b ∈ Ioc (0:ℝ) β, q * exp (-(b*T)) = exp (-(β*T)) := by
  let b := (0.0005 + log q)/T
  have hp := (exp_pos _).trans hq.1
  have hl := (lt_log_iff_exp_lt hp).mpr hq.1
  have hu := log_nonpos hp.le hq.2
  have h : b*T = 0.0005 + log q := div_mul_cancel₀ _ ht.ne'
  refine ⟨b,⟨div_pos (by linarith) ht, (div_le_iff₀ ht).mpr (by linarith)⟩,?_⟩
  rw [h,hb,neg_add,exp_add,mul_left_comm,exp_neg (log q),exp_log hp,mul_inv_cancel₀ hp.ne',
    mul_one]

theorem same_charge {β T q b : ℝ} (h : q * exp (-(b*T)) = exp (-(β*T)))
    (f a u : ℝ) :
    f*a*exp (-(β*T))*u = f*a*q*exp (-(b*T))*u := by rw [←h];ring

/-- Only the public counters and rationals determine table policy. -/
theorem recorded {X : Device} {n : ℕ} (x : Fin n → X.S) (j : ℕ) :
    |∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j), X.v (x k)| ≤ n := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun k _ => X.signed (x k))).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_filter_le _ _ |>.trans_eq (by simp)

theorem register {m n : ℕ} (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (m:ℤ)) (j : ℕ) :
    let k := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), x i
    (k+n*m).toNat < 2 ^ Sizing.bits (2*(n*m)+1) ∧ ((k+n*m).toNat:ℤ)-n*m = k := by
  intro k
  have hh : |k| ≤ (n:ℤ)*m := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (fun i _ => hx i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _ |>.trans_eq (by simp)) (by positivity)
  simpa only [Nat.cast_mul] using Sizing.signed (m:=n*m) k (by simpa using hh)

theorem quantized {X : Device} {n q : ℕ} (hn : 0 < n) (x : Fin n → X.S) :
    |⌊q*X.average x⌋| ≤ (q:ℤ) := by
  have hs : |∑ i, X.v (x i)| ≤ n := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using sum_le_sum (s:=Finset.univ) (fun i _ => X.signed (x i))
  have h : |(q:ℝ)*X.average x| ≤ q := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    rw [Device.average,abs_div,show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n),div_le_one (by positivity)]
    exact hs
  rw [abs_le]
  exact ⟨Int.le_floor.mpr (by push_cast;exact (abs_le.mp h).1),
    (Int.floor_le_floor ((abs_le.mp h).2)).trans_eq (by simp)⟩

end RenewableSelfRevision.Commissioning
