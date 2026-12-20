import RenewableSelfRevision.Hardware.Dose

open Real Set MeasureTheory
noncomputable section
namespace RenewableSelfRevision.Ensemble.Information

def choose (H J a b t : ℝ) :=
  t*((H*a+J*b)/2)+(1-t)*((J*a+H*b)/2)

def test (a b : ℝ) := if b ≤ a then (1:ℝ) else 0

def best (H J a b : ℝ) :=
  (H+J)*(a+b)/4+(H-J)*|a-b|/4

theorem optimum {H J : ℝ} (hh : J ≤ H) (a b : ℝ) :
    choose H J a b (test a b) = best H J a b ∧
    ∀ t ∈ Icc (0:ℝ) 1, choose H J a b t ≤ best H J a b := by
  by_cases h : b ≤ a
  · rw [test,if_pos h,best,abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨by unfold choose;ring,?_⟩
    intro t ht
    unfold choose
    linarith [mul_nonneg (sub_nonneg.mpr ht.2)
      (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h))]
  have hl := le_of_not_ge h
  rw [test,if_neg h,best,abs_of_nonpos (sub_nonpos.mpr hl)]
  refine ⟨by unfold choose;ring,?_⟩
  intro t ht
  unfold choose
  linarith [mul_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} {H J : ℝ}

def L (μ : Measure Ω) (a b : Ω → ℝ) := (∫ x, a x+b x ∂μ)/2
def tv (μ : Measure Ω) (a b : Ω → ℝ) := (∫ x, |a x-b x| ∂μ)/2

theorem delivery (ha : Integrable a μ) (hb : Integrable b μ) (hH : J ≤ H) :
    let U := (H+J)/2
    let V := U * L μ a b + (H-J)*tv μ a b/2
    (∫ x, choose H J (a x) (b x) (test (a x) (b x)) ∂μ) = V ∧
    ∀ (t u : Ω → ℝ), Integrable u μ → (∀ x, t x ∈ Icc (0:ℝ) 1) →
      (∀ x, u x ≤ choose H J (a x) (b x) (t x)) →
      ∀ δ s : ℝ, s ≤ δ + ∫ x, u x ∂μ → s ≤ δ+V := by
  intro U V
  have hc := ((ha.add hb).const_mul (H+J)).div_const 4
  have hd := ((ha.sub hb).abs.const_mul (H-J)).div_const 4
  simp only [Pi.add_apply,Pi.sub_apply] at hc hd
  have he : ∫ x, best H J (a x) (b x) ∂μ = V := by
    unfold best
    rw [integral_add hc hd,integral_div,integral_div,integral_const_mul,integral_const_mul]
    unfold V U L tv
    ring
  refine ⟨by simp_rw [fun x => (optimum hH (a x) (b x)).1];exact he,?_⟩
  intro t u hu ht hw δ s hs
  rw [←he]
  refine hs.trans (add_le_add_left (integral_mono hu (hc.add hd) ?_) _)
  exact fun x => (hw x).trans ((optimum hH _ _).2 _ (ht x))

theorem observable (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => test (a x) (b x)) :=
  Measurable.ite (measurableSet_le hb ha) measurable_const measurable_const

/-- Dual characterization for submeasures. Test functions may be signed. -/
theorem dual {f : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hf : ∀ x, |f x| ≤ 1) (hi : Integrable (fun x => (a x-b x)*f x) μ) :
    (∫ x, (a x-b x)*f x ∂μ)/2 ≤ tv μ a b := by
  refine div_le_div_of_nonneg_right (integral_mono hi (ha.sub hb).abs ?_) (by norm_num)
  intro x
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) (hf x)))

def sign (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

theorem sign_test (x : ℝ) : |sign x| ≤ 1 ∧ x*sign x = |x| := by
  unfold sign;split
  · simp [abs_of_nonneg ‹_›]
  simp [abs_of_neg (not_le.mp ‹_›)]

theorem contraction {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {c d : Ξ → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hf : ∃ f : Ω → ℝ, (∀ x, |f x| ≤ 1) ∧ Integrable (fun x => (a x-b x)*f x) μ ∧
      (∫ y, (c y-d y)*sign (c y-d y) ∂ν) = ∫ x, (a x-b x)*f x ∂μ) :
    tv ν c d ≤ tv μ a b := by
  obtain ⟨f,hf,hi,he⟩ := hf
  simp_rw [fun x => (sign_test x).2] at he
  rw [tv,he]
  exact dual ha hb hf hi

end RenewableSelfRevision.Ensemble.Information
