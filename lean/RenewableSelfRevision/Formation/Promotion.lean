import RenewableSelfRevision.Formation.Gate

open Real Set
noncomputable section
namespace RenewableSelfRevision.Formation.Promotion

/-- Two signs, with the selected report compared on the *live* cell.
A missing or dead report on either branch is an error at this test. -/
theorem report {a b ε : ℝ} (he : ε ∈ Ico (0:ℝ) 1)
    (ha : 1-ε ≤ a) (hb : b ∈ Icc (0:ℝ) ε) :
    0 < (a+b)/2 ∧ b/(a+b) ≤ ε/(1-ε) ∧
    (ε ≤ 10^(-7:ℤ) → 0.995 < a/(a+b)) := by
  have hp := sub_pos.mpr he.2
  have ht := ha.trans (le_add_of_nonneg_right hb.1)
  have hu := hp.trans_le ht
  refine ⟨by linarith, div_le_div₀ he.1 hb.2 hp ht,?_⟩
  intro hi
  rw [lt_div_iff₀ hu]
  norm_num at hi
  linarith [hb.2]

theorem ratio {a b x y p ε : ℝ} (hp : ε < p) (ha : p ≤ a)
    (hb : |b-a| ≤ ε) (hx : |x| ≤ a) (hy : |y-x| ≤ ε) :
    |y/b-x/a| ≤ 2*ε/(p-ε) := by
  have he := (abs_nonneg _).trans hb
  have h1 := (he.trans_lt hp).trans_le ha
  have h2 := sub_pos.mpr hp
  have h3 : p-ε ≤ b := by linarith [(abs_le.mp hb).1]
  have h4 := h2.trans_le h3
  have hr : |x/a| ≤ 1 := by rw [abs_div,abs_of_pos h1, div_le_one h1]; exact hx
  have hs : |(y-x) - (x/a)*(b-a)| ≤ 2*ε := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hr hb (abs_nonneg _) zero_le_one]
  rw [show y/b-x/a = ((y-x)-(x/a)*(b-a))/b by field_simp; ring,
    abs_div,abs_of_pos h4]
  exact div_le_div₀ (by positivity) hs h2 h3

theorem fitted {x y a b s : ℝ} (hs : s = 1 ∨ s = -1) (hy : 0 < s*y)
    (hx : 0 < |x|) (h : |x| < 0.03*|y|)
    (ha : |a-x| ≤ |x|/10) (hb : |b-y| ≤ |x|/10) :
    0 < s*b ∧ 0 < |a| ∧ |a| < |b|/10 := by
  have hu : |y| = s*y := by
    rcases hs with rfl|rfl
    · simpa using abs_of_pos (show 0 < y by linarith)
    rw [abs_of_neg (by linarith : y < 0)]
    ring
  have hu' : 0 < s*b := by
    rcases hs with rfl|rfl <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hv := abs_abs_sub_abs_le_abs_sub a x
  have hw := abs_abs_sub_abs_le_abs_sub b y
  exact ⟨hu',by linarith [(abs_le.mp hv).1],
    by linarith [(abs_le.mp hv).2,(abs_le.mp hw).1]⟩

/-- Exact projected update on the stored affine loss, using the
orientation s already installed. No claim concerns a physical tangent
prediction at the opposite detent. -/
theorem detent {a b s : ℝ} (hs : s = 1 ∨ s = -1) (hb : 0 < s*b)
    (ha : |a| < |b|/10) :
    let α := 2/|b|
    let L := fun x y => -(a*x+b*y)
    let d := L (-α*a) (-α*b)
    let w := L 0 (-α*b);
    -α*b = -2*s ∧ s + -α*b = -s ∧ 0 < d ∧
      sqrt ((-α*a)^2+(-α*b)^2) < 2.011 ∧
      0.99 < w/d ∧ w/d = 1/(1+(a/b)^2) := by
  have hv : |b| = s*b := by
    rcases hs with rfl|rfl
    · simpa using abs_of_pos (show 0 < b by linarith)
    rw [abs_of_neg (by linarith : b < 0)]
    ring
  have hp : 0 < |b| := by linarith
  have hn := abs_pos.mp hp
  have ht : a^2 < b^2/100 := by
    have hh := pow_lt_pow_left₀ ha (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [div_pow,sq_abs,sq_abs] at hh
    linarith
  have hh : -(2/|b|)*b = -2*s := by
    rw [hv]
    rcases hs with rfl|rfl <;> field_simp
  have hd : 0 < -(a*(-(2/|b|)*a)+b*(-(2/|b|)*b)) := by
    have hu := mul_pos (div_pos (by norm_num : (0:ℝ)<2) hp)
      (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hn))
    linarith
  dsimp only
  refine ⟨hh,by linarith,hd,?_,(lt_div_iff₀ hd).mpr ?_,?_⟩
  · rw [Real.sqrt_lt (by positivity),neg_mul,neg_mul,neg_sq,neg_sq,mul_pow,mul_pow,div_pow,sq_abs]
    have h2 := sq_pos_of_ne_zero hn
    field_simp
    rw [div_lt_iff₀ h2]
    linarith
    norm_num
  · linarith [mul_lt_mul_of_pos_left ht (div_pos (by norm_num : (0:ℝ)<2) hp)]
  · rw [div_eq_div_iff hd.ne' (by positivity)]
    field_simp
    ring

end RenewableSelfRevision.Formation.Promotion


namespace RenewableSelfRevision.Formation.Promotion

theorem catalyst {p a d : ℝ} (hp : 0.995 < p)
    (ha : a ∈ Ioo (0:ℝ) 4.1) (hd : 1/2 ≤ d) :
    0 < a/1000 ∧ a/1000 < 0.03*((2*p-1)*(d/2-a/1000)) := by
  have hh : 0.2459 < d/2-a/1000 := by linarith [ha.2]
  have ht := mul_lt_mul_of_pos_right (show 0.99 < 2*p-1 by linarith) (by linarith : 0 < d/2-a/1000)
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem exchange {p u a b r e k : ℝ} (hp : p ∈ Ioc (0.995:ℝ) 1) (hu : 0 < u)
    (ha : a ∈ Icc u (2*u)) (hb : b ∈ Icc u (2*u)) (hr : r ∈ Ioc (0.998:ℝ) 1)
    (he : e ∈ Ioo (0:ℝ) 0.0012) (hk : 0.139 < k) :
    let x := e*(0.05*p*a + 0.95*(1-p)*b)
    let y := r*k*(p*a-(1-p)*b)
    0 < x ∧ x < 0.00014*u ∧ 0.13*u < y ∧ x < 0.03*y := by
  have h1 := mul_nonneg (sub_nonneg.mpr hp.2) (hu.le.trans hb.1)
  have h2 := mul_le_mul (show 1-p ≤ 0.005 by linarith [hp.1])
    hb.2 (hu.le.trans hb.1) (by norm_num)
  have h3 := mul_le_mul hp.2 ha.2 (hu.le.trans ha.1) zero_le_one
  have h4 := mul_le_mul hp.1.le ha.1 hu.le (by linarith [hp.1])
  have h5 : 0 < 0.05*p*a + 0.95*(1-p)*b := by linarith
  have h6 := mul_lt_mul_of_pos_right he.2 h5
  have h7 := mul_le_mul hr.1.le hk.le (by norm_num) (by linarith [hr.1])
  have h8 := mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ p*a-(1-p)*b)
  dsimp only
  exact ⟨mul_pos he.1 h5,by linarith,by linarith,by linarith⟩

end RenewableSelfRevision.Formation.Promotion
