import RenewableSelfRevision.Recovery.Resolution
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

variable {u a b r m z : ℝ}

/-- a and b are the two weighted alive-minus-dead gaps. -/
theorem exchange (hp : p ∈ Icc (0.995:ℝ) 1) (hu : 0 < u)
    (ha : a ∈ Icc u (2*u)) (hb : b ∈ Icc u (2*u))
    (hr : r ∈ Ioc (0.998:ℝ) 1) (hm : 0 < m)
    (hz : z ∈ Icc m 0.0012) (hd : 0.139 < C) :
    let x := r*z*(0.05*p*a + 0.95*(1-p)*b)
    let y := r*C*(p*a - (1-p)*b)
    0.049*m*u < x ∧ x < 0.00014*u ∧ 0.13*u < y ∧
    0 < x ∧ x < 0.03*y := by
  intro x y
  have hp₀ : 0 ≤ p := by linarith [hp.1]
  have hw := sub_nonneg.mpr hp.2
  have hy : 0.985*u ≤ p*a - (1-p)*b := by
    linarith [mul_le_mul_of_nonneg_left ha.1 hp₀,
      mul_le_mul_of_nonneg_left hb.2 hw,mul_le_mul_of_nonneg_right hp.1 hu.le]
  have hx : 0.04975*u ≤ 0.05*p*a + 0.95*(1-p)*b := by
    linarith [mul_le_mul_of_nonneg_left ha.1 hp₀,
      mul_le_mul_of_nonneg_left hb.1 hw,mul_le_mul_of_nonneg_right hp.1 hu.le,mul_nonneg hw hu.le]
  have hu' : 0.05*p*a + 0.95*(1-p)*b ≤ 0.109*u := by
    linarith [mul_le_mul_of_nonneg_left ha.2 hp₀,
      mul_le_mul_of_nonneg_left hb.2 hw,mul_le_mul_of_nonneg_right hp.1 hu.le]
  have hr' : 0 < r := by linarith [hr.1]
  have h₁ : 0.049*m*u < x := by
    have hh := mul_le_mul (mul_le_mul hr.1.le hz.1 hm.le hr'.le) hx
      (by positivity) (mul_nonneg hr'.le (hm.le.trans hz.1))
    unfold x;linarith [mul_pos hm hu]
  have h₂ : x < 0.00014*u := by
    have hh := mul_le_mul (mul_le_mul hr.2 hz.2 (hm.le.trans hz.1) zero_le_one) hu'
      (le_trans (by positivity) hx) (by norm_num)
    unfold x;linarith
  have h₃ : 0.13*u < y := by
    have hh := mul_le_mul (mul_le_mul hr.1.le hd.le (by norm_num) hr'.le) hy
      (by positivity) (mul_nonneg hr'.le (by linarith))
    unfold y;linarith
  exact ⟨h₁,h₂,h₃,lt_trans (by positivity) h₁,by linarith⟩

theorem at_detent (hp : p ∈ Icc (0.995:ℝ) 1) (hu : 0 < u)
    (ha : a ∈ Icc u (2*u)) (hb : b ∈ Icc u (2*u))
    (hr : r ∈ Ioc (0.998:ℝ) 1) (hm : 0 < m)
    (hz : z ∈ Icc m 0.0012) :
    let x := -(r*z*(0.05*p*a + 0.95*(1-p)*b))
    let y := r*(0.95*0.05*log 19)*(p*a - (1-p)*b)
    0.049*m*u < -x ∧ -x < 0.00014*u ∧ 0.13*u < y ∧
    x < 0 ∧ |x| < 0.03*y := by
  intro x y
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := exchange hp hu ha hb hr hm hz Hardware.Threat.slope
  unfold x
  simp only [neg_neg,neg_neg_iff_pos,abs_neg,abs_of_pos h₄]
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem outward {x y s : ℝ} (hs : |s|=1) (hx : 0 < |a|) (h : |a| < 0.03*(s*b))
    (hp : |x-a| ≤ |a|/10) (hq : |y-b| ≤ |a|/10) :
    0 < s*y ∧ 0 < |x/y| ∧ |x/y| < 1/10 := by
  have he : |s*y-s*b| ≤ |a|/10 := by rw [←mul_sub,abs_mul,hs,one_mul];exact hq
  have hy : 0 < s*y := by linarith [(abs_le.mp he).1]
  have hh : |y| = s*y := by simpa [abs_mul,hs] using abs_of_pos hy
  have hu := abs_le.mp ((abs_abs_sub_abs_le_abs_sub x a).trans hp)
  rw [abs_div,hh]
  exact ⟨hy,div_pos (by linarith [hu.1]) hy,(div_lt_iff₀ hy).mpr
    (by linarith [hu.2,(abs_le.mp he).1])⟩

end RenewableSelfRevision.Recovery
