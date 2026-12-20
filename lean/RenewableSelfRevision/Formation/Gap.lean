import RenewableSelfRevision.Formation.Grip

open Real Set Finset Filter Topology RenewableSelfRevision.Upper RenewableSelfRevision.Entry
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Grip

def paid (a : ℕ → ℝ) (β : ℝ) := Cost (fun n => a n * exp (n*β))

theorem paid_limit {a : ℕ → ℝ} {β C L : ℝ} (ha : paid a β) (hc : 0 < C) (hl : 0 < L) :
    Tendsto (fun n => rateOf n (a n * (C * L^n))) atTop (𝓝 ((log L - β : ℝ) : EReal)) := by
  have he := scale (Clock.delay 0) (ha.mul_constant hc) (log L-β)
  refine (EReal.tendsto_coe.mpr he).congr' ?_
  filter_upwards [ha.positive] with n hn
  have hp := pos_of_mul_pos_left hn (exp_pos _).le
  rw [rateOf,if_pos (mul_pos hp (mul_pos hc (pow_pos hl _)))]
  simp only [Nat.sub_zero]
  congr 3
  rw [mul_right_comm _ (exp _),mul_assoc,←exp_add,show (n:ℝ)*β + n*(log L-β) = n*log L by ring,
    exp_nat_mul,exp_log hl,mul_assoc]

theorem weighted {F P a d : ℕ → ℝ} {L R C D β γ : ℝ}
    (hl : 0 < L) (hr : 0 < R) (hc : 0 < C) (hd : 0 < D)
    (ha : paid a β) (hb : paid d γ)
    (h1 : ∀ᶠ n in atTop, a n * (C * L^n) ≤ F n)
    (h2 : ∀ᶠ n in atTop, P n ≤ d n * (D * R^n)) :
    ((log L-β : ℝ) : EReal) ≤ liminf (fun n => rateOf n (F n)) atTop ∧
    limsup (fun n => rateOf n (P n)) atTop ≤ ((log R-γ : ℝ) : EReal) ∧
    (β-γ < log (L/R) →
      limsup (fun n => rateOf n (P n)) atTop < liminf (fun n => rateOf n (F n)) atTop) := by
  have he := liminf_le_liminf (h1.mono fun n hn => rateOf_mono n hn)
  have he' := limsup_le_limsup (h2.mono fun n hn => rateOf_mono n hn)
  rw [(paid_limit ha hc hl).liminf_eq] at he
  rw [(paid_limit hb hd hr).limsup_eq] at he'
  refine ⟨he,he',fun h => he'.trans_lt (lt_of_lt_of_le ?_ he)⟩
  rw [log_div hl.ne' hr.ne'] at h
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

end RenewableSelfRevision.Formation.Grip
