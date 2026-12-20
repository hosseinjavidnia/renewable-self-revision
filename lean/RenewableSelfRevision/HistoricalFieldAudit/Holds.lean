import RenewableSelfRevision.Remote.Entry
import RenewableSelfRevision.HistoricalDynamics.FieldBounds

/-! The sum of independent operational holding times. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory Real Set
open HistoricalDynamics.Fields

def holds : List ℝ → Measure ℝ
  | [] => Measure.dirac 0
  | k :: ks => ((expMeasure k).prod (holds ks)).map (fun p => p.1 + p.2)

def valid (ks : List ℝ) := ∀ k ∈ ks, 0 < k

theorem valid.cons {k : ℝ} {ks : List ℝ} (h : valid (k :: ks)) :
    0 < k ∧ valid ks :=
  ⟨h k List.mem_cons_self,fun i hi => h i (List.mem_cons_of_mem k hi)⟩

theorem holds_prob {ks : List ℝ} (h : valid ks) : IsProbabilityMeasure (holds ks) := by
  induction ks with
  | nil => rw [holds]; infer_instance
  | cons k ks ih =>
    letI := isProbabilityMeasure_expMeasure h.cons.1
    letI := ih h.cons.2
    rw [holds]
    exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem one_int {k : ℝ} (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure k) = ∫ x, (exponentialPDF k x).toReal * f x := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF k)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (Remote.Entry.density _)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  rfl

theorem one_discount {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) :
    (∫ x, exp (-(u*x)) ∂expMeasure k) = k/(k+u) := by
  letI := isProbabilityMeasure_expMeasure (add_pos_of_pos_of_nonneg hk hu)
  have he : (∫ x, (exponentialPDF (k+u) x).toReal) = 1 := by
    simpa using (one_int (k:=k+u) (fun _ => 1)).symm
  rw [one_int,← mul_one (k/(k+u)),← he,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
      mul_assoc,← exp_add,← mul_assoc (k/(k+u)),div_mul_cancel₀ _ (by positivity)]
    congr 2; ring
  simp [exponentialPDF_of_neg (not_le.mp hx)]

theorem discount {ks : List ℝ} (h : valid ks) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, exp (-(u*x)) ∂holds ks) = (ks.map (fun k => k/(k+u))).prod := by
  induction ks with
  | nil => simp [holds]
  | cons k ks ih =>
    letI := isProbabilityMeasure_expMeasure h.cons.1
    letI := holds_prob h.cons.2
    rw [holds,integral_map (by fun_prop) (by fun_prop),List.map_cons,List.prod_cons,
      ← ih h.cons.2,← one_discount h.cons.1 hu,← integral_prod_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      dsimp only
      rw [← exp_add]; congr 1; ring)

theorem next_cdf {k : ℝ} {ks : List ℝ} (h : valid (k :: ks)) (t : ℝ) :
    (holds (k :: ks)).real (Iic t) =
       ∫ x, (exponentialPDF k x).toReal * (holds ks).real (Iic (t-x)) := by
  letI := isProbabilityMeasure_expMeasure h.cons.1
  letI := holds_prob h.cons.2
  let E := {p : ℝ × ℝ | p.1+p.2 ≤ t}
  have he : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hc : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) ((expMeasure k).prod (holds ks)) :=
    (integrable_const _).indicator he
  rw [holds,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  change ((expMeasure k).prod (holds ks)).real E = _
  rw [← integral_indicator_one he,integral_prod _ hc,one_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [← integral_indicator_one measurableSet_Iic]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [E,indicator,le_sub_iff_add_le'])

theorem holds_cdf {ks : List ℝ} (h : valid ks) (t : ℝ) :
    (holds ks).real (Iic t) = if 0 ≤ t then duration ks t else 0 := by
  induction ks generalizing t with
  | nil =>
    simp [holds,measureReal_def,duration,indicator,apply_ite ENNReal.toReal]
  | cons k ks ih =>
    rw [next_cdf h]
    have he : (fun x => (exponentialPDF k x).toReal * (holds ks).real (Iic (t-x))) =
        (Icc 0 t).indicator (fun x => k*exp (-k*t)*(exp (k*(t-x))*duration ks (t-x))) := by
      funext x
      by_cases hx : 0 ≤ x
      · have hk := h.cons.1
        rw [exponentialPDF_of_nonneg hx,ENNReal.toReal_ofReal (by positivity),ih h.cons.2]
        by_cases hxt : x ≤ t
        · rw [if_pos (sub_nonneg.mpr hxt),indicator_of_mem (show x ∈ Icc 0 t from ⟨hx,hxt⟩)]
          rw [← mul_assoc (k*_),mul_assoc k (exp _) (exp _),← exp_add]
          congr 3; ring
        simp [hxt,hx,indicator,sub_nonneg]
      simp [exponentialPDF_of_neg (not_le.mp hx),indicator,hx]
    rw [he,integral_indicator measurableSet_Icc]
    split_ifs with ht
    · rw [duration,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun s => exp (k*s) * duration ks s),
        sub_self,sub_zero]
    · simp [Icc_eq_empty ht]

end RenewableSelfRevision.HistoricalFieldAudit
