import RenewableSelfRevision.Report.Binomial

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

theorem log_mass {n k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1) (hk : k ≤ n) :
    log (mass n p k) = log (n.factorial:ℝ) - log (k.factorial:ℝ) -
      log ((n-k).factorial:ℝ) + k*log p + ((n:ℝ)-k)*log (1-p) := by
  have hc : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc' : 0 < n.choose k := Nat.choose_pos hk
  have hk' := Nat.factorial_pos k
  have ht := Nat.factorial_pos (n-k)
  have he : 0 < 1-p := by linarith
  rw [mass,← hc]
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_sub hk]
  ring

theorem decision {n k m j : ℕ} {p u : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k ≤ n) (hm : m ≤ n) (hu : 0 < u) :
    u < (2:ℝ)^j * (mass n p k / mass n p m) ↔
    0 < log (m.factorial:ℝ) + log ((n-m).factorial:ℝ) -
      log (k.factorial:ℝ) - log ((n-k).factorial:ℝ)
      + ((k:ℝ)-m)*log (p/(1-p)) - (log u-j*log 2) := by
  have ha := mass_pos hp hq hk
  have hb := mass_pos hp hq hm
  rw [← Real.log_lt_log_iff hu (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div ha.ne' hb.ne', Real.log_div hp.ne' (by linarith),
    log_mass hp hq hk, log_mass hp hq hm]
  constructor <;> intro h <;> linarith

def tailRatio (n : ℕ) (p : ℝ) (k : ℕ) :=
  (((n:ℝ)-k)*p)/(((k:ℝ)+1)*(1-p))

theorem tail_recurrence {n k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k+1 ≤ n) : mass n p (k+1) = tailRatio n p k * mass n p k := by
  have hc := mass_pos hp hq (show k ≤ n by omega)
  rw [← div_eq_iff hc.ne',adjacent hp hq hk,tailRatio]
  have h : 0 < 1-p := by linarith
  field_simp
  ring

theorem tail_mono {n i k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hi : i ≤ k) (hk : k ≤ n) :
    0 ≤ tailRatio n p k ∧ tailRatio n p k ≤ tailRatio n p i := by
  have he : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hh : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hq' : 0 < 1-p := by linarith
  unfold tailRatio
  refine ⟨div_nonneg (mul_nonneg (by linarith) hp.le) (by positivity),?_⟩
  exact div_le_div₀ (mul_nonneg (by linarith) hp.le)
    (mul_le_mul_of_nonneg_right (by linarith) hp.le) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) hq'.le)

theorem tail_bound {n m h j : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hmh : m ≤ h) (hh : h+j ≤ n) (hm : nearMode n p m) :
    mass n p (h+j) ≤ tailRatio n p h ^ j * mass n p m := by
  induction j with
  | zero =>
    simp only [Nat.add_zero,pow_zero,one_mul] at *
    have ht := (log_ratio hp hq hm (le_trans hmh hh) hh).1
    have ha := mass_pos hp hq hh
    have hb := mass_pos hp hq (le_trans hmh hh)
    rcases eq_or_lt_of_le hmh with rfl|hs
    · exact le_rfl
    have hs' : (m:ℝ)+1 ≤ h := by exact_mod_cast hs
    have he : 1 ≤ |(h:ℝ)-m| := by linarith [le_abs_self ((h:ℝ)-m)]
    have hv : 0 ≤ variance n p := mul_nonneg (by positivity) (by linarith)
    have h₀ := le_trans (div_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr he)) (by positivity)) ht
    rw [Real.log_div ha.ne' hb.ne'] at h₀
    exact (Real.log_le_log_iff ha hb).mp (by linarith)
  | succ j ih =>
    rw [← Nat.add_assoc, tail_recurrence (k:=h+j) hp hq hh,pow_succ',mul_assoc]
    have hn : h+j ≤ n := by omega
    obtain ⟨_,h₂⟩ := tail_mono hp hq (show h ≤ h+j by omega) hn
    exact mul_le_mul h₂ (ih hn) (mass_pos hp hq hn).le
      (tail_mono hp hq (show h ≤ h by omega) (by omega : h ≤ n)).1

end RenewableSelfRevision.Report

