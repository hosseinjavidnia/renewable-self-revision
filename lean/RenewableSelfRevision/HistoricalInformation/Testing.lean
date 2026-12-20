import RenewableSelfRevision.HistoricalInformation.Entropy

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory InformationTheory Set Filter Topology ProbabilityTheory
open RenewableSelfRevision.Predictor
open scoped ENNReal Classical ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d p q : ℝ} {S : Set X}

theorem split (μ : Measure X) [IsProbabilityMeasure μ] (hs : MeasurableSet S) (a b : ℝ) :
    (∫ x, if x ∈ S then a else b ∂μ) = μ.real S*a + (1-μ.real S)*b := by
  let f := S.indicator (fun _ => a)
  let g := Sᶜ.indicator (fun _ => b)
  have he : (fun x => if x ∈ S then a else b) = f+g := by
    ext x;by_cases hx : x ∈ S <;>simp [f,g,Set.indicator,hx]
  rw [he,integral_add' ((integrable_const _).indicator hs)
    ((integrable_const _).indicator hs.compl),integral_indicator hs,integral_indicator hs.compl,
    setIntegral_const,setIntegral_const,measureReal_compl hs,measureReal_univ_eq_one]
  rfl

theorem convex_log {x y : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    p*log x+(1-p)*log y ≤ log (p*x+(1-p)*y) := by
  let z := p*x+(1-p)*y
  have hz : 0 < z := by
    rcases hp.1.eq_or_lt with h | h
    · simp [z,←h,hy]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hp.2) hy.le)
  have hi {u : ℝ} (hu : 0 < u) : (log u-log z)*z ≤ u-z := by
    have hh := log_le_sub_one_of_pos (div_pos hu hz)
    rw [log_div hu.ne' hz.ne'] at hh
    simpa [sub_mul,hz.ne'] using mul_le_mul_of_nonneg_right hh hz.le
  apply le_of_mul_le_mul_right _ hz
  have ha := mul_le_mul_of_nonneg_left (hi hx) hp.1
  have hb := mul_le_mul_of_nonneg_left (hi hy) (sub_nonneg.mpr hp.2)
  change _ ≤ log z*z
  linarith only [ha,hb,show z=p*x+(1-p)*y from rfl]

theorem test (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hs : MeasurableSet S) :
    exp (-d)/2 ≤ μ.real Sᶜ + ν.real S := by
  let p := μ.real S
  let q := ν.real S
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have he (r : ℝ) (hr : 0 < r) : exp (-d)/2 ≤ 1-p+q+r := by
    let x := 2*(q+r)
    let y := 2*(1-q+r)
    have hx : 0 < x := by unfold x;linarith [hq.1]
    have hy : 0 < y := by unfold y;linarith [hq.2]
    let f := fun z => if z ∈ S then -log x else -log y
    have hf : Measurable f := Measurable.ite hs measurable_const measurable_const
    have hh := dual hk hd hf (a:=max |-log x| |-log y|)
      (fun z => by unfold f;split;exact le_max_left ..;exact le_max_right ..)
    unfold f at hh
    simp_rw [apply_ite exp] at hh
    rw [split μ hs,split ν hs,exp_neg,exp_log hx,exp_neg,exp_log hy] at hh
    change p * -log x+(1-p) * -log y + 1 - (q*x⁻¹ + (1-q)*y⁻¹) ≤ d at hh
    have ha : q*x⁻¹ ≤ 1/2 := by rw [←div_eq_mul_inv,div_le_iff₀ hx];unfold x;linarith
    have hb : (1-q)*y⁻¹ ≤ 1/2 := by rw [←div_eq_mul_inv,div_le_iff₀ hy];unfold y;linarith
    have hc : -d ≤ log (p*x+(1-p)*y) := by linarith [convex_log hp hx hy]
    have hm : 0 < p*x+(1-p)*y := by
      rcases hp.1.eq_or_lt with h | h
      · simp [←h,hy]
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hp.2) hy.le)
    have hv := (le_log_iff_exp_le hm).mp hc
    unfold x y at hv
    linarith [mul_nonneg (sub_nonneg.mpr hp.2) hq.1]
  rw [measureReal_compl hs,measureReal_univ_eq_one]
  by_contra! h
  have hr : 0 < exp (-d)/2 - (1-p+q) := sub_pos.mpr h
  have hh := he _ (half_pos hr)
  change 1-p+q < _ at h
  linarith

theorem two_errors {α : ℝ}
    (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hs : MeasurableSet S) (hα : 0 < α) (h₀ : μ.real Sᶜ ≤ α) (h₁ : ν.real S ≤ α) :
    log (1/(4*α)) ≤ d := by
  have hh := test hk hd hs
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity),←div_le_iff₀' (exp_pos d)]
  rw [exp_neg,←one_div] at hh
  linarith

end RenewableSelfRevision.HistoricalInformation
