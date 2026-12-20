import RenewableSelfRevision.Ensemble.Polynomial

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Ensemble

def balanceAge (a : ℝ) (k : ℕ) (T : ℝ) := (T-k*log T)/a

theorem hurdle (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ (k:ℝ)*log T ≤ T/2 := by
  let c : ℝ := 4*(k+1)
  have hc : 0 < c := by unfold c;positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*k*log c)]
    with T hT hh
  have ht := zero_lt_one.trans_le hT
  have he := log_le_sub_one_of_pos (div_pos ht hc)
  rw [log_div ht.ne' hc.ne'] at he
  have hi : (k:ℝ)*(T/c) ≤ T/4 := by
    rw [←mul_div_assoc,div_le_div_iff₀ hc (by norm_num)]
    unfold c
    linarith
  exact ⟨hT,by linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]⟩

theorem width {a : ℝ} (ha : 0 < a) (k : ℕ) (A B : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ((n:ℝ) < balanceAge a k T - C → n*a - T + k*log (1+n) < A) ∧
      (balanceAge a k T + C < n → B < n*a - T + k*log (1+n)) := by
  let L := (k:ℝ)*log (1/(2*a))
  let U := (k:ℝ)*log (1+1/a)
  let C := (1+|U-A|+|B-L|)/a
  have hc : 0 < C := by unfold C; positivity
  have he : C*a = 1+|U-A|+|B-L| := div_mul_cancel₀ _ ha.ne'
  have hu : U-A < C*a := by linarith [le_abs_self (U-A),abs_nonneg (B-L)]
  have hl : B-L < C*a := by linarith [le_abs_self (B-L),abs_nonneg (U-A)]
  refine ⟨C,hc,?_⟩
  filter_upwards [hurdle k] with T ht
  intro n
  have ht' := zero_lt_one.trans_le ht.1
  have h₀ : (0:ℝ) < 1+n := by positivity
  have h₁ : balanceAge a k T*a = T-k*log T :=
    div_mul_cancel₀ _ ha.ne'
  constructor
  · intro hn
    have hh := mul_lt_mul_of_pos_right hn ha
    have ht₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (log_nonneg ht.1)
    have h : 1+(n:ℝ) ≤ T*(1+1/a) := by
      apply (mul_le_mul_iff_left₀ ha).mp
      rw [mul_assoc T,add_mul,one_mul,add_mul,one_div,inv_mul_cancel₀ ha.ne']
      linarith [mul_pos hc ha,mul_le_mul_of_nonneg_right ht.1 ha.le]
    have hm := log_le_log h₀ h
    rw [log_mul ht'.ne' (by positivity)] at hm
    unfold U at hu
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)]
  intro hn
  have hh := mul_lt_mul_of_pos_right hn ha
  have h : T*(1/(2*a)) ≤ 1+(n:ℝ) := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith [ht.2,mul_pos hc ha]
  have hm := log_le_log (by positivity) h
  rw [log_mul ht'.ne' (by positivity)] at hm
  unfold L at hl
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)]

theorem log_ratio {x s r b : ℝ} (hx : 0 < x) (hs : 0 < s) (hr : 0 < r)
    (hb : 0 < b) (k n : ℕ) :
    log (s*comparisonTerm k r n / (x*b^n)) =
      n*log (r/b) - log (x/s) + k*log (1+n) := by
  unfold comparisonTerm
  rw [log_div (by positivity) (by positivity),log_mul hs.ne' (by positivity),
    log_mul hx.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_div hr.ne' hb.ne',log_div hx.ne' hs.ne',log_pow,log_pow,log_pow]
  ring

theorem single_input {x : ℝ} (hx : 0 < x) (d j a : ℕ) :
    log (x^a/(x^2*x^d*x^j)) =
      ((d:ℝ)+2+j-a)*log (1/x) := by
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,one_div,log_inv]
  push_cast
  ring


theorem compare_duration {b r l u L U : ℝ} (hb : 0 < b) (hr : b < r)
    (hl : 0 < l) (hu : 0 < u) (hL : 0 < L) (hU : 0 < U) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ {x s : ℝ}, 0 < x → 0 < s → log (x/s) = T →
      ∀ n : ℕ, ∀ {p q : ℝ}, p ∈ Set.Icc (l*(x*b^n)) (u*(x*b^n)) →
        q ∈ Set.Icc (L*(s*comparisonTerm k r n)) (U*(s*comparisonTerm k r n)) →
          ((n:ℝ) < balanceAge (log (r/b)) k T - C → q < p) ∧
          (balanceAge (log (r/b)) k T + C < n → p < q) := by
  obtain ⟨C,hC,h⟩ := width (log_pos ((one_lt_div hb).mpr hr)) k (log (l/U)) (log (u/L))
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht
  intro x s hx hs he n p q hp hq
  have hh := ht n
  rw [←he,←log_ratio hx hs (hb.trans hr) hb] at hh
  have hr' := term_pos (hb.trans hr) k n
  rw [log_lt_log_iff (by positivity) (div_pos hl hU),div_lt_div_iff₀ (by positivity) hU,
    log_lt_log_iff (div_pos hu hL) (by positivity),div_lt_div_iff₀ hL (by positivity)] at hh
  constructor
  · intro hn
    have := hh.1 (by rwa [he])
    exact hq.2.trans_lt (lt_of_lt_of_le (by linarith) hp.1)
  intro hn
  have := hh.2 (by rwa [he])
  exact hp.2.trans_lt (lt_of_lt_of_le (by linarith) hq.1)

end RenewableSelfRevision.Ensemble
