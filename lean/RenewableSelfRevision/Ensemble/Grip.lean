import RenewableSelfRevision.Ensemble.External
import RenewableSelfRevision.Hardware.Wet
import RenewableSelfRevision.Formation.Transfer

open Set Real MeasureTheory RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

def hold (κ Z τ D : ℝ) := (1-exp (-(κ*Z)))*exp (-(τ*D))

theorem range {κ Z τ D : ℝ} (h : 0 ≤ κ*Z) (h' : 0 ≤ τ*D) :
    hold κ Z τ D ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h))) (exp_pos _).le,
    mul_le_one₀ (sub_le_self 1 (exp_pos _).le) (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr h'))⟩

theorem no_hit (r : ℝ → ℝ) (hr : Continuous r) (S : ℝ → ℝ)
    (hS : S 0 = 1) (k : ℝ)
    (h : ∀ t, HasDerivAt S (-(k*r t)*S t) t) (T : ℝ) :
    S T = exp (-(k*∫ t in (0:ℝ)..T, r t)) := by
  let A (t : ℝ) := k*∫ s in (0:ℝ)..t, r s
  have hd (t) : HasDerivAt (fun x => exp (A x)*S x) 0 t := by
    have hh : HasDerivAt A (k*r t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
        hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).const_mul k
    convert hh.exp.mul (h t) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=T) (fun t _ => hd t) intervalIntegrable_const
  have ha : A 0 = 0 := by simp [A]
  simp [ha,hS] at he
  rw [exp_neg,←one_div,eq_div_iff (exp_pos _).ne',mul_comm]
  exact sub_eq_zero.mp he.symm

theorem law {p d : ℝ → ℝ} (hp : Continuous p) (hd : Continuous d)
    (p₀ κ τ T : ℝ) (U V : ℝ → ℝ) (hu : U 0 = 1) (hv : V 0 = 1)
    (h : ∀ t, HasDerivAt U (-(κ*max (p t-p₀) 0)*U t) t)
    (k : ∀ t, HasDerivAt V (-(τ*|d t|)*V t) t) :
    (1-U T)*V T = hold κ (∫ t in (0:ℝ)..T, max (p t-p₀) 0) τ
      (∫ t in (0:ℝ)..T, |d t|) := by
  rw [no_hit _ ((hp.sub continuous_const).max continuous_const) U hu κ h,
    no_hit _ hd.abs V hv τ k,hold]

theorem guarantee {κ Z m : ℝ} (hk : 0 ≤ κ) (hm : m ≤ Z) (τ : ℝ) :
    1-exp (-(κ*m)) ≤ hold κ Z τ 0 := by
  rw [hold,mul_zero,neg_zero,exp_zero,mul_one]
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hk))) _

theorem fails {κ Z τ D z d : ℝ} (hk : 0 ≤ κ) (ht : 0 ≤ τ) (hd : 0 ≤ D)
    (hz : 0 ≤ Z) (h : Z ≤ z ∨ d ≤ D) :
    hold κ Z τ D ≤ max (1-exp (-(κ*z))) (exp (-(τ*d))) := by
  rcases h with h|h
  · apply le_max_of_le_left
    refine le_trans (mul_le_of_le_one_right
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hz))))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hd)))) ?_
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hk))) _
  exact le_max_of_le_right ((mul_le_of_le_one_left (exp_pos _).le
    (sub_le_self _ (exp_pos _).le)).trans
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ht))))

theorem unavoidable {p t γ A B : ℝ} (hp : 0 < p) (ht : 0 < t) (hg : 0 < γ) (ha : B < A) :
    let gain := p*(1-exp (-(γ*t)))
    0 < gain ∧ p-p*exp (-(γ*t)) = gain ∧
    p*A - p*(exp (-(γ*t))*A+(1-exp (-(γ*t)))*B) = gain*(A-B) ∧
    0 < gain*(A-B) := by
  intro gain
  have hh : 0 < gain := mul_pos hp
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hg ht))))
  exact ⟨hh,by unfold gain;ring,by unfold gain;ring,mul_pos hh (sub_pos.mpr ha)⟩

end RenewableSelfRevision.Ensemble.Grip
