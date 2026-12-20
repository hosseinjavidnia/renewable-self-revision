import RenewableSelfRevision.Triangle.Pairing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Here the event is measured against all 4^n input words. We always prove
eventual positivity before using a real logarithm in a limiting statement.
The value assigned to log 0 in the real library has no effect on a limit.
-/
noncomputable section
namespace RenewableSelfRevision.Triangle
open Finset Filter Real Topology
open scoped Classical

def mass (S : Finset (List Act)) (n : ℕ) := (S.card:ℝ) / 4^n

def rate (S : Finset (List Act)) (n : ℕ) := log (mass S n) / (n:ℝ)

def events (b : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) := band b d n (n * ε)

def currentRate (b : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) := rate (events b d ε n) n

theorem mass_pos {S : Finset (List Act)} {n : ℕ} (h : 0 < (S.card:ℝ)) :
    0 < mass S n := div_pos h (by positivity)

theorem rate_eq {S : Finset (List Act)} {n : ℕ} (h : 0 < (S.card:ℝ)) :
    rate S n = (log S.card - n*log 4) / n := by
  rw [rate,mass,log_div h.ne' (by positivity),log_pow]

theorem log_lower {n : ℕ} (hn : 0 < n) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {S : Finset (List Act)} (h : c * (4*r)^n ≤ (S.card:ℝ)) :
    0 < (S.card:ℝ) ∧ log r + log c / n ≤ rate S n := by
  have hp : 0 < c * (4*r)^n := by positivity
  have hs := hp.trans_le h
  have hlog := log_le_log hp h
  rw [log_mul hc.ne' (by positivity),log_pow,log_mul (by norm_num) hr.ne'] at hlog
  refine ⟨hs,?_⟩
  rw [rate_eq hs,le_div_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem log_upper {n : ℕ} (hn : 0 < n) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {S : Finset (List Act)} (hs : 0 < (S.card:ℝ)) (h : (S.card:ℝ) ≤ C * (4*r)^n) :
    rate S n ≤ log r + log C / n := by
  have hlog := log_le_log hs h
  rw [log_mul hC.ne' (by positivity),log_pow,log_mul (by norm_num) hr.ne'] at hlog
  rw [rate_eq hs,div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem live_rate (b : ℕ) :
    (∀ n, 0 < mass (live b full n) n) ∧
    Tendsto (fun n => rate (live b full n) n) atTop (𝓝 (log (factorB b))) := by
  obtain ⟨c,C,hc,hC,h⟩ := live_bounds b
  have hr := factorB_pos b
  have pos (n : ℕ) : 0 < ((live b full n).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (h n).1
  have lim (x : ℝ) : Tendsto (fun n : ℕ => log (factorB b) + log x / n)
      atTop (𝓝 (log (factorB b))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := log (factorB b))).add
        ((tendsto_const_nhds (x := log x)).div_atTop tendsto_natCast_atTop_atTop)
  refine ⟨fun n => mass_pos (pos n), tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim c) (lim C) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn using (log_lower hn hc hr (h n).1).2
  · filter_upwards [eventually_gt_atTop 0] with n hn using log_upper hn hC hr (pos n) (h n).2

theorem current_upperA {b : ℕ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ ε : ℝ, ∀ n : ℕ, 0 < n →
    0 < ((events b false ε n).card:ℝ) →
    currentRate b false ε n ≤ log (factorA b + q/2) - ε * log q +
      (log C - b * log q) / n := by
  obtain ⟨C,hC,h⟩ := weighted_upper hb
  refine ⟨C,hC,fun q hq h1 ε n hn hs => ?_⟩
  have ha := factorA_pos hb
  have hlog := log_le_log (mul_pos hs (rpow_pos_of_pos hq _)) (h q hq h1 n (n * ε))
  rw [log_mul hs.ne' (by positivity),log_rpow hq,log_mul hC.ne' (by positivity),
    log_pow,log_mul (by norm_num) (by positivity)] at hlog
  rw [currentRate,rate_eq hs,div_le_iff₀ (by positivity : 0 < (n:ℝ)),
      add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem paired_estimate {b n m p : ℕ} (hb : 0 < b) (hp : p ≤ 1)
    (e : n = 2*m+2*b+p) {ε c : ℝ} (hc : 0 < c)
    (h : c*(4*factorB b)^m ≤ ((live b full m).card:ℝ)) (hw : 1 ≤ n * ε) :
    0 < ((events b true ε n).card:ℝ) ∧
    log (factorB b) + (2*log c - (2*b+1)*|log (4*factorB b)| - 2*log n) / n ≤
      currentRate b true ε n := by
  have hn : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by positivity
  have hr := factorB_pos b
  have ht : 0 < c * (4*factorB b)^m := by positivity
  have pbd : (live b full m).card ^ 2 ≤ n^2 * (events b true ε n).card := by
    have hu : 2*m+1 ≤ n := by omega
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 2))
    unfold events
    rw [e] at hw ⊢
    exact pair_count hp hw
  have pbdr : (((live b full m).card:ℝ))^2 ≤
      (n:ℝ)^2 * ((events b true ε n).card:ℝ) := by exact_mod_cast pbd
  have bd := (pow_le_pow_left₀ ht.le h 2).trans pbdr
  have hl := pow_pos ht 2
  have hs := pos_of_mul_pos_right (hl.trans_le bd) (sq_nonneg _)
  have he := log_le_log hl bd
  rw [log_pow,log_mul hc.ne' (by positivity),log_pow,
      log_mul (by positivity) hs.ne',log_pow] at he
  have hp' : (n:ℝ) - 2*m ≤ 2*b + 1 := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show n ≤ 2*b+1+2*m by omega)
  have hm' : (0:ℝ) ≤ n - 2*(m:ℝ) := sub_nonneg.mpr (by
    exact_mod_cast (show 2*m ≤ n by omega))
  have hlower := mul_le_mul (le_abs_self (log (4*factorB b))) hp' hm' (abs_nonneg _)
  rw [log_mul (by norm_num) hr.ne'] at he hlower
  refine ⟨hs,?_⟩
  rw [currentRate,rate_eq hs,le_div_iff₀ hnr,add_mul,div_mul_cancel₀ _ hnr.ne',
      log_mul (by norm_num) hr.ne']
  norm_num at he
  linarith only [he,hlower]

end RenewableSelfRevision.Triangle
