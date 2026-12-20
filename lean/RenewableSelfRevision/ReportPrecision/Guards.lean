import RenewableSelfRevision.Report.Binomial
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace RenewableSelfRevision.ReportPrecision
open RenewableSelfRevision.Report Real

/-- The probability encoding is fixed when both directed endpoints fall in one cell. -/
theorem nearest {l p h D : ℝ} (hd : 0 < D) (hp : 0 ≤ p) (hl : l ≤ p) (hh : p ≤ h)
    (same : ⌊D*l+1/2⌋₊ = ⌊D*h+1/2⌋₊) :
    |(⌊D*l+1/2⌋₊:ℝ)/D-p| ≤ 1/(2*D) := by
  have he : ⌊D*l+1/2⌋₊ = ⌊D*p+1/2⌋₊ := by
    apply le_antisymm
    · exact Nat.floor_mono (add_le_add_right (mul_le_mul_of_nonneg_left hl hd.le) _)
    · rw [same]
      exact Nat.floor_mono (add_le_add_right (mul_le_mul_of_nonneg_left hh hd.le) _)
  rw [he,abs_le]
  have h₁ := Nat.floor_le (show 0 ≤ D*p+1/2 by positivity)
  have h₂ := Nat.lt_floor_add_one (D*p+1/2)
  generalize (⌊D*p+1/2⌋₊:ℝ) = y at h₁ h₂ ⊢
  constructor <;> field_simp <;> linarith

/-- Only use an upper likelihood-loss approximation when its denominator is positive.
    The lower test uses the variance floor plus one before forming its denominator. -/
theorem floor_filter {v f t loss y a b : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f)
    (h : f ≤ v) (hv : v ≤ f+1) (hl : bracket v t loss) (ha : a ≤ y) (hb : y ≤ b) (h0 : 0 ≤ b) :
    (0 < f-t-1 → t*(t+1) < 2*a*(f-t-1) → loss < y) ∧
    (2*b*(f+t+2) < t*(t-1) → y < loss) := by
  constructor
  · intro hn hc
    have hu := hl.2 (by linarith)
    refine lt_of_le_of_lt hu (lt_of_lt_of_le ?_ ha)
    rw [div_lt_iff₀ (by linarith)]
    have ap : 0 ≤ a := by
      by_contra! h'
      have h'' := mul_neg_of_neg_of_pos (show 2*a < 0 by linarith) hn
      nlinarith
    nlinarith
  · intro hc
    refine lt_of_le_of_lt hb (lt_of_lt_of_le ?_ hl.1)
    rw [lt_div_iff₀ (by linarith)]
    nlinarith

/-- Every integer classifier result is a decision on the full uniform. -/
theorem decisions {n k m j : ℕ} {p u f a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k ≤ n) (hm : m ≤ n) (hm' : nearMode n p m)
    (hu : 0 < u) (hf : 0 ≤ f) (h : f ≤ variance n p) (hv : variance n p ≤ f+1)
    (ha : a ≤ -log u + j*log 2) (hb : -log u + j*log 2 ≤ b) (h0 : 0 ≤ b) :
    let t := |(k:ℝ)-m|
    (0 < f-t-1 → t*(t+1) < 2*a*(f-t-1) → u < (2:ℝ)^j*(mass n p k/mass n p m)) ∧
    (2*b*(f+t+2) < t*(t-1) → (2:ℝ)^j*(mass n p k/mass n p m) < u) := by
  dsimp only
  have hpos := mass_pos hp hq hk
  have hpom := mass_pos hp hq hm
  obtain ⟨hl,hr⟩ := floor_filter (abs_nonneg _) hf h hv (log_ratio hp hq hm' hm hk) ha hb h0
  constructor
  · intro he hc
    rw [← Real.log_lt_log_iff hu (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
    linarith [hl he hc]
  · intro hc
    rw [← Real.log_lt_log_iff (by positivity) hu,Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
    linarith [hr hc]

/-- Prefix logarithms are bracketed by the rounded head table, including an unseen suffix. -/
theorem mantissa {u x z l h a b : ℝ} (j r : ℕ) (hu : 0 < u)
    (hl : 0 < x) (hx : x ≤ u*2^r) (hz : u*2^r ≤ z)
    (hal : a ≤ -log z) (hah : -log x ≤ b) (hll : l ≤ log 2) (hhh : log 2 ≤ h) :
    ((r:ℝ)+j)*l+a ≤ -log u+j*log 2 ∧ -log u+j*log 2 ≤ ((r:ℝ)+j)*h+b := by
  have hp := Real.log_le_log hl hx
  have hq := Real.log_le_log (hl.trans_le hx) hz
  rw [Real.log_mul hu.ne' (by positivity),Real.log_pow] at hp hq
  have hc : 0 ≤ (r:ℝ)+j := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left hll hc]
  · linarith [mul_le_mul_of_nonneg_left hhh hc]

private theorem log_contract {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
    y-x ≤ log y-log x := by
  have he := hx.trans_le h
  have z := Real.log_le_sub_one_of_pos (div_pos hx he)
  rw [Real.log_div hx.ne' he.ne'] at z
  have v : (log x-log y+1)*y ≤ x := by
    rw [← le_div_iff₀ he]
    linarith
  nlinarith [Real.log_le_log hx h]

/-- An undecided positive prefix brackets the likelihood threshold up to the log-rounding error. -/
theorem cutoff {x u y q ε : ℝ} (hx : 0 < x) (hu : x ≤ u) (hu' : u ≤ y) (hy : y ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 ≤ ε)
    (hl : log q-log y ≤ ε) (hh : log x-log q ≤ ε) :
    |u-q| ≤ y-x+ε := by
  have hxq : x-q ≤ ε := by
    rcases le_total x q with h|h
    · linarith
    exact (log_contract hq h (hu.trans (hu'.trans hy))).trans hh
  have hqy : q-y ≤ ε := by
    rcases le_total q y with h|h
    · linarith
    exact (log_contract (hx.trans_le (hu.trans hu')) h hq').trans hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option exponentiation.threshold 10000 in
theorem error_accounts :
    10^202*10^145 < (2:ℕ)^1153 ∧
    10^202*10^100*8*10^600 < (2:ℕ)^3072 ∧
    10^202*10^196*(10^196+1)*4*10^260 < (2:ℕ)^2858 := by decide

/-- The nonpositive numerator and negative denominator explain the reversed choices. -/
theorem geometric_interval {z d a b c e : ℝ} (ha : a ≤ z) (hc : z ≤ c) (hc0 : c ≤ 0)
    (hb : b ≤ d) (he : d ≤ e) (he0 : e < 0) :
    c/b ≤ z/d ∧ z/d ≤ a/e := by
  rw [← neg_div_neg_eq c b,← neg_div_neg_eq z d,← neg_div_neg_eq a e]
  constructor
  · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

theorem geometric_decide {z d a b c e : ℝ} (ha : a ≤ z) (hc : z ≤ c) (hc0 : c ≤ 0)
    (hb : b ≤ d) (he : d ≤ e) (he0 : e < 0) (n : ℕ) :
    (n ≤ ⌊c/b⌋₊ → n < ⌊z/d⌋₊+1) ∧
    (⌊c/b⌋₊ = ⌊a/e⌋₊ → ⌊c/b⌋₊+1 = ⌊z/d⌋₊+1) := by
  obtain ⟨hl,hh⟩ := geometric_interval ha hc hc0 hb he he0
  have h₁ := Nat.floor_mono hl
  have h₂ := Nat.floor_mono hh
  constructor <;> intro h <;> omega

/-- The exact integer comparison used in the test plan. -/
def term (x d i : ℕ) := Nat.choose 2500 i * x^i * (d-x)^(2500-i)
def two (x d : ℕ) := (d-x)^2498 * ((d-x)^2+2500*x*(d-x)+3123750*x^2)
def three (x d : ℕ) := two x d + 2601042500*x^3*(d-x)^2497

theorem tail_counts (x d : ℕ) :
    two x d = term x d 0 + term x d 1 + term x d 2 ∧
    three x d = two x d + term x d 3 := by
  have h₁ : Nat.choose 2500 1 = 2500 := Nat.choose_one_right 2500
  have h₂ : Nat.choose 2500 2 = 3123750 := by
    have e := Nat.choose_succ_right_eq 2500 1
    rw [h₁] at e
    norm_num at e
    omega
  have h₃ : Nat.choose 2500 3 = 2601042500 := by
    have e := Nat.choose_succ_right_eq 2500 2
    rw [h₂] at e
    norm_num at e
    omega
  simp only [three,two,term,h₁,h₂,h₃,Nat.choose_zero_right,Nat.sub_zero,pow_zero,one_mul,
             show 2500-1=2499 by decide,show 2500-2=2498 by decide,show 2500-3=2497 by decide]
  refine ⟨?_,trivial⟩
  ring

set_option exponentiation.threshold 10000 in
set_option maxHeartbeats 3200000 in
theorem critical :
    160*two 4609 20000000 < 159*20000000^2500 ∧
    160*three 4609 20000000 ≥ 159*20000000^2500 ∧
    1000*three 3 1000 < 59*1000^2500 ∧
    1000*three 1 200 < 2*200^2500 := by decide

end RenewableSelfRevision.ReportPrecision
