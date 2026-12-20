import RenewableSelfRevision.Replacement.Window

noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter Topology MeasureTheory Real Set
open scoped Classical
variable {r p T d : ℝ} {F : ℝ → ℝ}

/-- Interval form of the predictable successful-event intensity cap.
Count attempts only while there is no success on the history. -/
theorem first_success (hp : 0 ≤ p) (hT : 0 ≤ T) (h : F 0 = 0)
    (hc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → F t - F s ≤ p*(t-s)*(1-F s)) :
    F T ≤ 1 - exp (-(p*T)) := by
  rw [le_sub_comm]
  apply le_of_tendsto (Real.tendsto_one_add_div_pow_exp (-(p*T)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (p*T))] with n hn
  have hn' := lt_of_le_of_lt (by positivity : 0 ≤ p*T) hn
  let a := fun i : ℕ => 1-F (i*(T/n))
  have ha (i : ℕ) (hi : i < n) :
      a i - a (i+1) ≤ p*T/n * a i := by
    have hu : ((i+1:ℕ):ℝ)*(T/n) ≤ T := by
      rw [←mul_div_assoc,div_le_iff₀ hn']
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((i+1:ℕ):ℝ) ≤ n) hT).trans_eq
        (mul_comm ..)
    have hv := hc (i*(T/n)) ((i+1:ℕ)*(T/n)) (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) (by positivity)) hu
    unfold a
    push_cast at *
    rw [mul_div_assoc p T]
    linarith
  have hh := avoided (n:=n) (p:=p*T/n) ⟨by positivity, (div_le_one hn').mpr hn.le⟩ a
    (by simp [a,h]) ha
  simpa only [a,mul_div_cancel₀ _ hn'.ne',neg_div,sub_eq_add_neg] using hh

theorem bottleneck {n m : ℕ} (hr : 0 ≤ r) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T)
    (h : F 0 = 0) (hm : MonotoneOn F (Icc 0 T))
    (hc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      F t - F s ≤ r * tail n m p * (t-s)*(1-F s)) :
    paid T d F ≤ r*tail n m p/(r*tail n m p+d)*(1-exp (-((r*tail n m p+d)*T))) := by
  have hp' := mul_nonneg hr (tail_bounds (n:=n) (m:=m) hp).1
  apply deadline hd hp' hT
  · rw [←uIcc_of_le hT] at hm
    have hf := hm.intervalIntegrable (μ:=volume) (a:=0) (b:=T)
    exact hf.continuousOn_mul (show ContinuousOn (fun s => d*exp (-(d*s))) (uIcc 0 T)
      from (show Continuous (fun s : ℝ => d*exp (-(d*s))) by fun_prop).continuousOn)
  intro x hx
  exact first_success hp' hx.1 h (fun s t hs hst ht => hc s t hs hst (ht.trans hx.2))

end RenewableSelfRevision.Replacement
