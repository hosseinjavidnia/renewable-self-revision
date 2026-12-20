import RenewableSelfRevision.Lower.Current

/-! Discard the excess steps only after imposing a shrinking *average*
current on the complete words. This ordering handles unattainable
exact counts and arbitrarily small positive tolerances at fixed N. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Filter Topology Real

def count (N n : ℕ) := n/N + 1

theorem count_ge {N : ℕ} (hN : 0 < N) (n : ℕ) : n ≤ count N n * N := by
  rw [count,mul_comm]
  exact (Nat.lt_mul_div_succ n hN).le

theorem count_le (N n : ℕ) : count N n * N ≤ n+N := by
  rw [count,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self n N) _

theorem count_growth {N : ℕ} (hN : 0 < N) : Tendsto (count N) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*N)] with n hn
  exact ((Nat.le_div_iff_mul_le hN).mpr hn).trans (Nat.le_succ _)

theorem eventual_count {N : ℕ} (hN : 0 < N) {η a b ε c r : ℝ} (hc : 0 < c)
    (ha : 0 < a) (he : 0 < η) (hε : a*η < ε) (hr : N*r < log (c/2)-η) :
    ∀ᶠ n : ℕ in atTop,
      a*((count N n:ℝ)*η)+b ≤ n*ε ∧
      exp (n*r) ≤ (c/2 * exp (-η)) ^ (count N n) / 2 := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (sub_pos.mpr hε)
  have h2 := (tendsto_natCast_atTop_atTop.comp (count_growth hN)).atTop_mul_const
    (sub_pos.mpr hr)
  filter_upwards [h1.eventually (eventually_ge_atTop (a*η+b)),
    h2.eventually (eventually_ge_atTop (log 2+(N:ℝ)*|r|))] with n hn hm
  constructor
  · have hb : (count N n : ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (show count N n ≤ n+1 from Nat.succ_le_succ (Nat.div_le_self _ _))
    nlinarith only [hn,mul_le_mul_of_nonneg_right hb (mul_pos ha he).le]
  · have hleft : (n:ℝ) ≤ (count N n:ℝ)*N := by exact_mod_cast count_ge hN n
    have hright : (count N n:ℝ)*N ≤ (n:ℝ)+N := by exact_mod_cast count_le N n
    have heq : (n:ℝ)*r - (count N n:ℝ)*N*r ≤ (N:ℝ)*|r| := by
      rw [← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hleft)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    rw [← Real.le_log_iff_exp_le (by positivity),log_div (by positivity) (by norm_num),
      log_pow,log_mul (by positivity) (exp_pos _).ne',log_exp]
    change log 2 + N*|r| ≤ (count N n:ℝ)*(log (c/2)-η-N*r) at hm
    linarith only [hm,heq]

theorem cut_parameters {N : ℕ} (hN : 0 < N) {a b ε c r : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε) (hr : (N:ℝ)*r < log (c/2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      a*((count N n:ℝ)*η)+b ≤ n*ε ∧ exp (n*r) ≤ (c/2 * exp (-η)) ^ (count N n) / 2 := by
  obtain ⟨η,hη,hh⟩ := exists_between (lt_min (div_pos hε ha)
    (show 0 < log (c/2)-(N:ℝ)*r from sub_pos.mpr hr))
  rw [lt_min_iff] at hh
  exact ⟨η,hη,eventual_count hN hc ha hη ((lt_div_iff₀' ha).mp hh.1) (by linarith)⟩

end RenewableSelfRevision.Lower
