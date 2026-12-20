import RenewableSelfRevision.Boundary.Wait

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Scale
open Real Renewal
variable {e a b m t d : ℝ}

def pass (e a m t : ℝ) :=
  0 < t ∧ 1-e ≤ exp (-(a*t)) ∧ e < pulse m a t

theorem upper (he : e < 1) (ha : 0 < a) :
    1-e ≤ exp (-(a*t)) ↔ t ≤ -log (1-e)/a := by
  rw [← log_le_log_iff (by linarith : 0 < 1-e) (exp_pos _),log_exp,le_div_iff₀ ha]
  constructor <;> intro h <;> linarith

theorem lower (hm : 0 < m) (ha : 0 ≤ a) (he : e < m/(m+a)) :
    e < pulse m a t ↔ -log (1-e*(m+a)/m)/(m+a) < t := by
  have hh : 0 < m+a := by positivity
  have hp : 0 < 1-e*(m+a)/m := sub_pos.mpr (by
    rw [div_lt_iff₀ hm,one_mul]; exact (lt_div_iff₀ hh).mp he)
  rw [pulse_eq t hm ha,div_lt_iff₀ hh,show -log (1-e*(m+a)/m) < t*(m+a) ↔
      -((m+a)*t) < log (1-e*(m+a)/m) by constructor <;> intro <;> linarith,
      lt_log_iff_exp_lt hp]
  field_simp
  constructor <;> intro <;> linarith

theorem no_band (hm : 0 < m) (ha : 0 ≤ a) (he : m/(m+a) ≤ e) : ¬pass e a m t := by
  intro h
  have hx := he.trans_lt h.2.2
  rw [pulse_eq t hm ha] at hx
  exact (not_le_of_gt hx) (mul_le_of_le_one_right (by positivity) (by linarith [exp_pos (-(m+a)*t)]))

theorem logBound (he : 0 < e) (hu : e < 1/2) : 0 < -log (1-e) ∧ -log (1-e) < 1 := by
  have hp : 0 < 1-e := by linarith
  refine ⟨neg_pos.mpr (log_neg hp (by linarith)),?_⟩
  have hl : exp (-1) < 1-e := by
    rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith [add_one_le_exp 1]
  linarith [(lt_log_iff_exp_lt hp).mpr hl]

theorem strong (ha : 0 ≤ a) (h : a ≤ 1) : 1/2 < pulse 4 a 1 := by
  rw [pulse_eq _ (by norm_num) ha]
  have hw : 4/5 ≤ (4:ℝ)/(4+a) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hd : 4/5 ≤ 1-exp (-(4+a)*1) := by
    rw [mul_one,exp_neg]
    have hi : (exp (4+a))⁻¹ ≤ 1/5 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]; linarith [add_one_le_exp (4+a)]
    linarith
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 4/5*(4/5))
    (mul_le_mul hw hd (by norm_num) (by positivity))

theorem scaled (hd : 0 < d) (ha : 0 ≤ a) (hm : 0 < m) :
    pass e (d*a) (d*m) (1/d) ↔ 1-e ≤ exp (-a) ∧ e < pulse m a 1 := by
  rw [pass,pulse_eq _ (by positivity) (by positivity),pulse_eq _ hm ha,
    show d*a*(1/d) = a by field_simp,show -(d*m+d*a)*(1/d) = -(m+a) by field_simp,
    show d*m/(d*m+d*a) = m/(m+a) by rw [←mul_add,mul_div_mul_left _ _ hd.ne'],mul_one]
  exact and_iff_right (by positivity)

theorem disjoint (he : 0 < e) (hu : e < 1/2) :
    ∃ d : ℝ,0 < d ∧ pass e e 4 1 ∧ pass e (d*e) (d*4) (1/d) ∧
      ∀ t,pass e e 4 t → ¬pass e (d*e) (d*4) t := by
  let d := e^2/8
  have hd : 0 < d := by unfold d; positivity
  have h1 : 1-e ≤ exp (-e) := by linarith [add_one_le_exp (-e)]
  have h2 := hu.trans (strong he.le (by linarith))
  refine ⟨d,hd,⟨one_pos,by simpa using h1,h2⟩,(scaled hd he.le (by norm_num)).mpr ⟨h1,h2⟩,?_⟩
  intro t h g
  have ht := ((le_div_iff₀ he).mp ((upper (by linarith) he).mp h.2.1)).trans_lt (logBound he hu).2
  have hx := g.2.2
  rw [pulse_eq _ (by positivity) (by positivity)] at hx
  have hb : 1-exp (-(d*4+d*e)*t) ≤ (d*4+d*e)*t := by
    linarith [add_one_le_exp (-(d*4+d*e)*t)]
  have hw := (hx.trans_le (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq
    (show d*4/(d*4+d*e)*((d*4+d*e)*t)=d*4*t by field_simp)
  unfold d at hw
  nlinarith [mul_lt_mul_of_pos_left ht he]

theorem blind (he : 0 < e) (hu : e < 1/2)
    (ha : 0 ≤ a) (hb : a ≤ -log (1-e)) : pass e a 4 1 := by
  refine ⟨one_pos,?_,hu.trans (strong ha (hb.trans (logBound he hu).2.le))⟩
  rw [← log_le_log_iff (by linarith : 0 < 1-e) (exp_pos _),log_exp];linarith

end RenewableSelfRevision.HistoricalBasal.Scale
