import RenewableSelfRevision.Entry.Campaign

/-! The two time limits along any cofinal sequence of the specified
residue, followed by shrinking tolerance. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Campaign
open Filter Finset Real Markov Graph Upper
open scoped Topology Classical
variable {Ω X : Type*} {S E : Ω → Type*} [∀ ω, Fintype (E ω)]
  [NormedAddCommGroup X] (P : Campaign S E X) (C : Set X)

theorem weighted (ω : Ω) (b : ℝ) :
    Tendsto (fun n : ℕ => log (P.entry ω n * exp (n*b))/n) atTop (𝓝 (b-P.beta ω)) := by
  have h := (P.price ω).add_const b
  rw [neg_add_eq_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_mul (P.positive ω n).ne' (exp_pos _).ne',log_exp,add_div,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable [Fintype Ω] [NormedSpace ℝ X] [∀ ω, Fintype (S ω)] (M a : ℕ)

theorem lower_estimate (hm : ∀ ω, Divisible (S ω) M) {b : ℝ}
    (hb : (b:EReal) < P.best C M a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → exp (n*b) ≤ P.Z C ε n := by
  obtain ⟨ω,x,hx,hh⟩ := P.beat C M a hb
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_sub_iff_add_lt.mp hh)
  have ht := (P.weighted ω d).eventually_const_lt (lt_sub_iff_add_lt.mpr hd)
  filter_upwards [ht,(P.ticket ω).lower_bound (hm ω) hx hd' he,eventually_gt_atTop 0]
    with n hn hu hp ha
  refine le_trans ?_ (single_le_sum (f := fun i => P.entry i n * (P.ticket i).mass C ε n)
    (fun i _ => mul_nonneg (P.positive i n).le ((P.ticket i).mass_nn C ε n)) (mem_univ ω))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu ha) (P.positive ω n).le)
  rw [← log_le_log_iff (exp_pos _) (mul_pos (P.positive ω n) (exp_pos _)),log_exp]
  exact ((lt_div_iff₀' (by positivity : (0:ℝ) < n)).mp hn).le

theorem upper_estimate (hc : IsClosed C) {b : ℝ} (hb : P.best C M a < (b:EReal)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → P.Z C ε n ≤ exp (n*b) := by
  obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real hb
  obtain ⟨d,hd,hd'⟩ := exists_between (EReal.coe_lt_coe_iff.mp hq')
  have hh (ω : Ω) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a →
      P.entry ω n * (P.ticket ω).mass C ε n ≤ exp (n*d) := by
    have hu := (P.ticket ω).upper M a C hc (b := q + P.beta ω)
      (fun x hx => sub_lt_iff_lt_add.mp (P.bounded C M a hq ω x hx))
    have ht := P.weighted ω (q + P.beta ω)
    rw [add_sub_cancel_right] at ht
    filter_upwards [hu] with ε he
    filter_upwards [he,ht.eventually_lt_const hd,eventually_gt_atTop 0] with n hn hl hp ha
    refine le_trans (mul_le_mul_of_nonneg_left (hn ha) (P.positive ω n).le) ?_
    rw [← log_le_log_iff (mul_pos (P.positive ω n) (exp_pos _)) (exp_pos _),log_exp]
    exact ((div_lt_iff₀' (by positivity : (0:ℝ) < n)).mp hl).le
  have hv := upper_price (Clock.delay 0)
    (Cost.constant (show 0 < (Fintype.card Ω : ℝ)+1 by positivity)) hd'
  filter_upwards [eventually_all.mpr hh] with ε he
  filter_upwards [eventually_all.mpr he,hv] with n hn hc' ha
  refine (sum_le_sum (s := univ) (fun ω _ => hn ω ha)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (exp_pos _).le) hc'

variable (u : ℕ → ℕ)

def history (ε : ℝ) (k : ℕ) := rateOf (u k) (P.Z C ε (u k))
def high (ε : ℝ) := limsup (P.history C u ε) atTop
def low (ε : ℝ) := liminf (P.history C u ε) atTop

theorem central (hc : IsClosed C) (hm : ∀ ω, Divisible (S ω) M)
    (hu : Tendsto u atTop atTop) (ha : ∀ᶠ k in atTop, Nat.ModEq M (u k) a) :
    Tendsto (P.low C u) (𝓝[>] 0) (𝓝 (P.best C M a)) ∧
    Tendsto (P.high C u) (𝓝[>] 0) (𝓝 (P.best C M a)) := by
  have h1 (b : EReal) (hb : b < P.best C M a) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), b < P.low C u ε := by
    obtain ⟨d,hd,hd'⟩ := EReal.exists_between_coe_real hb
    filter_upwards [self_mem_nhdsWithin] with ε he
    refine hd.trans_le (le_liminf_of_le (h := ?_))
    filter_upwards [hu.eventually (P.lower_estimate C M a hm hd' he),ha,
      hu.eventually (eventually_gt_atTop 0)] with k hk hq hp
    exact (rateOf_exp hp d).symm.trans_le (rateOf_mono _ (hk hq))
  have h2 (b : EReal) (hb : P.best C M a < b) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), P.high C u ε < b := by
    obtain ⟨d,hd,hd'⟩ := EReal.exists_between_coe_real hb
    filter_upwards [P.upper_estimate C M a hc hd] with ε he
    refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hd'
    filter_upwards [hu.eventually he,ha,hu.eventually (eventually_gt_atTop 0)] with k hk hq hp
    exact (rateOf_mono _ (hk hq)).trans_eq (rateOf_exp hp d)
  have h (ε : ℝ) : P.low C u ε ≤ P.high C u ε := liminf_le_limsup
  exact ⟨tendsto_order.mpr ⟨h1,fun b hb => (h2 b hb).mono fun ε he => (h ε).trans_lt he⟩,
    tendsto_order.mpr ⟨fun b hb => (h1 b hb).mono (fun ε he => he.trans_le (h ε)),h2⟩⟩

end RenewableSelfRevision.Entry.Campaign
