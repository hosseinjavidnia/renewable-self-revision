import RenewableSelfRevision.Formation.Moments
import RenewableSelfRevision.Multiplier.Limits

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Sensitivity Finset Real
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] (s : Supply) (Q : Law S A) (o : S)
  (J : S → A → ℝ)

def explained := s.d*(1-s.d)*mean J o Q^2 /
  (2*(s.d*covariance J J o Q+s.d*(1-s.d)*mean J o Q^2))

def amount (fresh : Bool) :=
  if fresh then s.d*(1-s.d)*π^2/4 else s.d*(1-s.d)*Multiplier.K (s.explained Q o J)

theorem measured (fresh : Bool) :
    Multiplier.lawVariance (s.period Q) o (s.driver Q o J fresh) bill = 2*s.d*(1-s.d) := by
  rw [Multiplier.variance_covariance,s.use_variance]

theorem portion (fresh : Bool) (hj : ∀ i a, J i a = 0 ∨ J i a = 1) :
    Multiplier.lawFraction (s.period Q) o (s.driver Q o J fresh) bill read =
      if fresh then 0 else s.explained Q o J := by
  rw [Multiplier.scalar_lawFraction,s.use_cov,s.measured,s.mark_variance _ _ _ _ hj]
  cases fresh
  · simp only [Bool.false_eq_true, if_false, variance, explained]
    have h1 := s.dpos
    have h2 := sub_pos.mpr s.d_range.2
    rw [mul_pow,mul_pow]
    by_cases h : s.d * covariance J J o Q + s.d * (1 - s.d) * mean J o Q ^ 2 = 0
    · simp [h]
    field_simp
  simp

theorem amount_eq (fresh : Bool) (hj : ∀ i a, J i a = 0 ∨ J i a = 1) :
    Multiplier.lawVariance (s.period Q) o (s.driver Q o J fresh) bill / 2 *
      Multiplier.K (Multiplier.lawFraction (s.period Q) o (s.driver Q o J fresh) bill read) =
        s.amount Q o J fresh := by
  rw [s.measured,s.portion _ _ _ _ hj]
  cases fresh <;> simp only [amount,ite_true,Bool.false_eq_true,ite_false,Multiplier.K_zero] <;> ring

theorem ordering (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < Q.p i a ∧ J i a = 1) :
    0 < s.amount Q o J true ∧ s.amount Q o J true < s.amount Q o J false := by
  obtain ⟨hp,hq⟩ := marked Q o J hj hm
  have hd := s.dpos
  have hd' := sub_pos.mpr s.d_range.2
  have h : 0 < s.explained Q o J := by unfold explained; positivity
  have h1 : s.explained Q o J ≤ 1 := by
    unfold explained
    rw [div_le_one (by positivity)]
    linarith [mul_nonneg hd.le hq, mul_pos (mul_pos hd hd') (sq_pos_of_pos hp)]
  have he := Multiplier.K_gt_zero h h1
  simp only [amount,ite_true,Bool.false_eq_true,ite_false]
  exact ⟨by positivity,by linarith [mul_lt_mul_of_pos_left he (mul_pos hd hd')]⟩

end RenewableSelfRevision.Formation.Supply
