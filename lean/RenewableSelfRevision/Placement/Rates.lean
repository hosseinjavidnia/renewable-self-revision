import RenewableSelfRevision.Placement.Counts
/- Adapted from RenewableSelfRevision.Triangle.LogRates and Ordered. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Here the event is measured against all 2^n input words. We always prove
eventual positivity before using a real logarithm in a limiting statement.
The value assigned to log 0 in the real library has no effect on a limit.
-/
noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Finset Filter Real Topology
open scoped Classical

def mass (S : Finset (List Act)) (n : ℕ) := (S.card:ℝ) / 2^n

def rate (S : Finset (List Act)) (n : ℕ) := log (mass S n) / (n:ℝ)

def events (b : ℕ) (ε : ℝ) (n : ℕ) := band b n (n * ε)

def currentRate (b : ℕ) (ε : ℝ) (n : ℕ) := rate (events b ε n) n

theorem mass_pos {S : Finset (List Act)} {n : ℕ} (h : 0 < (S.card:ℝ)) :
    0 < mass S n := div_pos h (by positivity)

theorem rate_eq {S : Finset (List Act)} {n : ℕ} (h : 0 < (S.card:ℝ)) :
    rate S n = (log S.card - n*log 2) / n := by
  rw [rate,mass,log_div h.ne' (by positivity),log_pow]

theorem log_lower {n : ℕ} (hn : 0 < n) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {S : Finset (List Act)} (h : c * (2*r)^n ≤ (S.card:ℝ)) :
    0 < (S.card:ℝ) ∧ log r + log c / n ≤ rate S n := by
  have hp : 0 < c * (2*r)^n := by positivity
  have hs := hp.trans_le h
  have hlog := log_le_log hp h
  rw [log_mul hc.ne' (by positivity),log_pow,log_mul (by norm_num) hr.ne'] at hlog
  refine ⟨hs,?_⟩
  rw [rate_eq hs,le_div_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem log_upper {n : ℕ} (hn : 0 < n) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {S : Finset (List Act)} (hs : 0 < (S.card:ℝ)) (h : (S.card:ℝ) ≤ C * (2*r)^n) :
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
    0 < ((events b ε n).card:ℝ) →
    currentRate b ε n ≤ log (factorA b + q/2) - ε * log q +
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


def logRate (p : ℕ → ℝ) (n : ℕ) := log (p n) / (n:ℝ)

def Ordered (p : ℝ → ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < p ε n) ∧
  Tendsto (fun ε => limsup (logRate (p ε)) atTop) (𝓝[>] 0) (𝓝 (log r)) ∧
  Tendsto (fun ε => liminf (logRate (p ε)) atTop) (𝓝[>] 0) (𝓝 (log r))

theorem lowerA {b : ℕ} (hb : 0 < b) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    0 < ((events b ε n).card:ℝ) ∧
      log (factorA b) + c / n ≤ currentRate b ε n := by
  obtain ⟨c,hc,h⟩ := clean_lower b
  refine ⟨log c,fun ε he => ?_⟩
  filter_upwards [eventually_gt_atTop 0,Triangle.window he b] with n hn hw
  exact log_lower hn hc (factorA_pos hb)
    ((h n).trans (Nat.cast_le.mpr (card_le_card (clean_band b n hw))))

theorem current_first {b : ℕ} (hb : 0 < b) : Ordered (fun ε n => mass (events b ε n) n) (factorA b) := by
  obtain ⟨c,lo⟩ := lowerA hb
  obtain ⟨C,_,up⟩ := current_upperA hb
  have hp := factorA_pos hb
  have upper : Tendsto (fun ε : ℝ => log (factorA b + ε/2) - ε * log ε) (𝓝[>] 0)
      (𝓝 (log (factorA b))) := by
    have q : Tendsto (fun ε : ℝ => factorA b + ε/2) (𝓝[>] 0) (𝓝 (factorA b)) := by
      simpa using (tendsto_const_nhds (x := factorA b)).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ)))).div_const 2)
    have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simp only [rpow_one] at h
    simpa only [sub_zero,mul_comm (log _)] using (q.log hp.ne').sub h
  have bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      log (factorA b) ≤ liminf (currentRate b ε) atTop ∧
      liminf (currentRate b ε) atTop ≤ limsup (currentRate b ε) atTop ∧
      limsup (currentRate b ε) atTop ≤ log (factorA b + ε/2) - ε * log ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with ε he he'
    apply Triangle.between (Triangle.log_term _ c) (Triangle.log_term _ (log C - b*log ε))
    · exact (lo ε he).mono fun _ h => h.2
    · filter_upwards [eventually_gt_atTop 0,lo ε he] with n hn h using
        up ε he he'.le ε n hn h.1
  refine ⟨fun ε he => (lo ε he).mono fun _ h => mass_pos h.1,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (bd.mono fun _ h => h.1.trans h.2.1) (bd.mono fun _ h => h.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (bd.mono fun _ h => h.1) (bd.mono fun _ h => h.2.1.trans h.2.2)


end RenewableSelfRevision.Placement.Line
