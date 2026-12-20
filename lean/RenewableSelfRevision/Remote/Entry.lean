import RenewableSelfRevision.Remote.Cost
import Mathlib.Probability.Distributions.Exponential

/-! One seat and one conducting lead on each side. All four races
are independent, and later service is conditioned on their paid formation. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Entry
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal Classical

abbrev Part := Bool × Bool
def contact := {u : ℝ × ℝ | u.1 < u.2}
def contest (a b : ℝ) := (expMeasure a).prod (expMeasure b)
def complete : Set (Part → ℝ × ℝ) := univ.pi (fun _ => contact)
def clocks (a b : Part → ℝ) := Measure.pi fun i => contest (a i) (b i)
def entry (a b : Part → ℝ) := (clocks a b).real complete

theorem measurable : MeasurableSet contact :=
  measurableSet_lt measurable_fst measurable_snd

theorem tail {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    expMeasure b (Ioi x) = ENNReal.ofReal (exp (-(b*x))) := by
  letI := isProbabilityMeasure_expMeasure hb
  have he : (expMeasure b).real (Ioi x) = exp (-(b*x)) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,←cdf_eq_real,cdf_expMeasure_eq hb,
      if_pos hx,measureReal_univ_eq_one]
    ring
  exact (ENNReal.ofReal_toReal (measure_ne_top (expMeasure b) (Ioi x))).symm.trans
    (congrArg ENNReal.ofReal he)

theorem density (a : ℝ) : Measurable (exponentialPDF a) :=
  (measurable_exponentialPDFReal a).ennreal_ofReal

theorem win {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (contest a b).real contact = a/(a+b) := by
  letI := isProbabilityMeasure_expMeasure hb
  have hn := add_pos ha hb
  have hm : Measurable (fun x : ℝ => expMeasure b (Ioi x)) :=
    measurable_measure_prodMk_left measurable
  have he : exponentialPDF a * (fun x => expMeasure b (Ioi x)) =
      fun x => ENNReal.ofReal (a/(a+b)) * exponentialPDF (a+b) x := by
    ext x
    rw [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [tail hb hx,exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←mul_assoc (a/(a+b)),div_mul_cancel₀ _ hn.ne',mul_assoc,←exp_add]
      congr 3
      ring
    simp [exponentialPDF_of_neg (not_le.mp hx)]
  rw [measureReal_def,contest,Measure.prod_apply measurable]
  change (∫⁻ x, expMeasure b (Ioi x) ∂volume.withDensity (exponentialPDF a)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (density a) hm,he,
    lintegral_const_mul _ (density _),lintegral_exponentialPDF_eq_one hn,mul_one,
    ENNReal.toReal_ofReal (by positivity)]

variable {a b : Part → ℝ}

theorem independent (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ i, IsProbabilityMeasure (contest (a i) (b i)) := by
  intro i
  letI := isProbabilityMeasure_expMeasure (ha i)
  letI := isProbabilityMeasure_expMeasure (hb i)
  unfold contest
  infer_instance

theorem product (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    entry a b = ∏ i, a i/(a i + b i) := by
  letI := independent ha hb
  rw [entry,clocks,complete,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => win (ha i) (hb i)

theorem retained (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (clocks a b).real completeᶜ = 1 - entry a b ∧ 0 < entry a b ∧ entry a b < 1 := by
  letI := independent ha hb
  haveI : IsProbabilityMeasure (clocks a b) := by unfold clocks; infer_instance
  constructor
  · have hm : MeasurableSet complete := MeasurableSet.pi Set.countable_univ (fun _ _ => measurable)
    rw [measureReal_compl hm,
      measureReal_univ_eq_one]
    rfl
  rw [product ha hb]
  have hp (i : Part) := div_pos (ha i) (add_pos (ha i) (hb i))
  refine ⟨Finset.prod_pos (fun i _ => hp i),?_⟩
  simpa using Finset.prod_lt_prod_of_nonempty (s:=Finset.univ) (g:=fun _ => (1:ℝ))
    (fun i _ => hp i)
    (fun i _ => (div_lt_one (add_pos (ha i) (hb i))).mpr (lt_add_of_pos_right _ (hb i)))
    Finset.univ_nonempty

theorem paid_limit {r p : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hr : 0 < r)
    (hp : 0 < p) (hp' : p < 1) (s : Bool) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*log (r / renewal (entry a b) r p s B)) atTop
      (𝓝 (π^2/2 * ((1-p)/p))) :=
  swap_cost (retained ha hb).2.1 hr hp hp' s

end RenewableSelfRevision.Remote.Entry
