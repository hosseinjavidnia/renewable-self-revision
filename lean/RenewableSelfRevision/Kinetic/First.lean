import RenewableSelfRevision.Boundary.Races
import RenewableSelfRevision.Predictor.Race

/-! A competing pair with nonnegative rates. Zero rates are disabled.
For every measurable time event the winning reaction factor separates
from the wait. No conditioning on eventual successful trials. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.First
open MeasureTheory ProbabilityTheory Set Real Filter Boundary.Clock Learning
open scoped ENNReal Classical

def law (k b : ℝ) := (timer k).prod (timer b)
def take (k b : ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < k ∧ z.1 ∈ S ∧ (0 < b → z.1 < z.2)}
def skip (k b : ℝ) (S : Set ℝ) := Prod.swap ⁻¹' take b k S
def ring (k b : ℝ) (S : Set ℝ) := take k b S ∪ skip k b S
def mark (k b : ℝ) := k/(k+b)

instance (k b : ℝ) : IsProbabilityMeasure (law k b) := by unfold law; infer_instance

variable {k b t : ℝ} {S : Set ℝ}

theorem measurable_take (k b : ℝ) (hs : MeasurableSet S) : MeasurableSet (take k b S) := by
  simp only [take,setOf_and,setOf_forall]
  exact (MeasurableSet.const _).inter ((measurable_fst hs).inter
    (MeasurableSet.iInter fun _ => measurableSet_lt measurable_fst measurable_snd))

theorem measurable_ring (k b : ℝ) (hs : MeasurableSet S) : MeasurableSet (ring k b S) :=
  (measurable_take k b hs).union (measurable_swap (measurable_take b k hs))

theorem exclusive (k b : ℝ) (S : Set ℝ) : Disjoint (take k b S) (skip k b S) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  exact (hz.2.2 hy.1).not_ge (hy.2.2 hz.1).le

theorem winning (hk : 0 ≤ k) (hb : 0 ≤ b) (hs : MeasurableSet S) :
    (law k b).real (take k b S) = mark k b * (timer (k+b)).real S := by
  rcases hk.eq_or_lt with rfl|hk
  · simp [take,mark]
  let f := fun x => timer b (Prod.mk x ⁻¹' take k b S)
  have hm : Measurable f := measurable_measure_prodMk_left (measurable_take _ _ hs)
  have he : exponentialPDF k * f = S.indicator
      (fun x => ENNReal.ofReal (mark k b) * exponentialPDF (k+b) x) := by
    funext x
    rw [Pi.mul_apply]
    by_cases h : x ∈ S
    · have hq : Prod.mk x ⁻¹' take k b S = quiet b x := by ext; simp [take,h,hk,quiet]
      rw [indicator_of_mem h]
      rcases lt_or_ge x 0 with hx|hx
      · simp [exponentialPDF_of_neg hx]
      unfold f mark
      rw [hq,one hb hx,exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←mul_assoc (k/(k+b)),div_mul_cancel₀ _ (by positivity),mul_assoc,←exp_add]
      congr 3
      ring
    have hu : Prod.mk x ⁻¹' take k b S = ∅ := by ext; simp [take,h]
    simp [f,hu,indicator_of_notMem h]
  rw [measureReal_def,law,Measure.prod_apply (measurable_take _ _ hs),timer,if_pos hk]
  change (∫⁻ x, f x ∂volume.withDensity (exponentialPDF k)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (Remote.Entry.density _) hm,he,
    lintegral_indicator hs,lintegral_const_mul _ (Remote.Entry.density _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold mark; positivity),
    measureReal_def,timer,if_pos (by positivity : 0 < k+b),←withDensity_apply _ hs]
  rfl

theorem losing (hk : 0 ≤ k) (hb : 0 ≤ b) (hs : MeasurableSet S) :
    (law k b).real (skip k b S) = mark b k * (timer (k+b)).real S := by
  rw [skip,law,Measure.measurePreserving_swap.measureReal_preimage
    (measurable_take _ _ hs).nullMeasurableSet,←law,winning hb hk hs,add_comm b k]

theorem completion (hk : 0 ≤ k) (hb : 0 ≤ b) (h : 0 < k+b) (hs : MeasurableSet S) :
    (law k b).real (ring k b S) = (timer (k+b)).real S := by
  rw [ring,measureReal_union (exclusive ..) (measurable_swap (measurable_take _ _ hs)),
    winning hk hb hs,losing hk hb hs,←add_mul,mark,mark,add_comm b k,←add_div,div_self h.ne',one_mul]

theorem ultimate (hk : 0 ≤ k) (hb : 0 < b) :
    (law k b).real (take k b univ) = mark k b ∧ (law k b).real (ring k b univ) = 1 := by
  rw [winning hk hb.le MeasurableSet.univ,completion hk hb.le (by positivity) MeasurableSet.univ,
    measureReal_univ_eq_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem by_time (hk : 0 ≤ k) (hb : 0 ≤ b) (h : 0 < k+b) (ht : 0 ≤ t) :
    (law k b).real (ring k b (Iic t)) = 1-exp (-((k+b)*t)) := by
  haveI := isProbabilityMeasure_expMeasure h
  rw [completion hk hb h measurableSet_Iic,timer,if_pos h,←cdf_eq_real,cdf_expMeasure_eq h,if_pos ht]

theorem local_repair (hk : 0 ≤ k) (hb : 0 < b) (ht : 0 ≤ t) :
    (law k b).real (take k b (Iic t)) = repair k b t := by
  have h : 0 < k+b := by positivity
  rw [winning hk hb.le measurableSet_Iic,←completion hk hb.le h measurableSet_Iic,
    by_time hk hb.le h ht,repair_eq _ _ _ h,mark]

theorem given (hk : 0 ≤ k) (hb : 0 < b)
    (hs : MeasurableSet S) (hp : 0 < (law k b).real (ring k b S)) :
    (law k b).real (take k b S) / (law k b).real (ring k b S) = mark k b := by
  rw [winning hk hb.le hs,←completion hk hb.le (by positivity) hs,mul_div_cancel_right₀ _ hp.ne']

end RenewableSelfRevision.Kinetic.First
