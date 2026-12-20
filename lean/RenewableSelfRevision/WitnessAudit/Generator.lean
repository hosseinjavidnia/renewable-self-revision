import RenewableSelfRevision.WitnessAudit.Remainder
import RenewableSelfRevision.HistoricalFieldAudit.Moment
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Reflection
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
variable {L x d b : ℝ} {f : ℝ → ℝ}

theorem pushed (hL : 0 < L) (x : ℝ) (v : ℝ≥0) :
    (gaussianReal x v).map (face hL) = (gaussianReal (face hL x) v).map (face hL) := by
  have law (z : ℝ) : (gaussianReal z v).map (face hL) =
      (gaussianReal 0 v).map (fun d => face hL (z+d)) := by
    have hu := Measure.map_map (measurable_face hL)
      (show Measurable (fun d : ℝ => z+d) from measurable_const.add measurable_id)
      (μ:=gaussianReal 0 v)
    rwa [gaussianReal_map_const_add,zero_add] at hu
  rw [law,law]
  rcases project hL x with h|h
  · rw [funext h]
  rw [funext h]
  have hu := Measure.map_map ((measurable_face hL).comp
    (measurable_const (a:=face hL x) |>.add (measurable_id (α:=ℝ))))
    (show Measurable (fun d : ℝ => -d) from measurable_id.neg) (μ:=gaussianReal 0 v)
  rw [gaussianReal_map_neg,neg_zero] at hu
  simpa only [Function.comp_def,sub_eq_add_neg,id_eq] using hu.symm

def step (hL : 0 < L) (f : ℝ → ℝ) (x t : ℝ) (z : ℝ) :=
  rest hL f x (√t*z) * z^2

theorem generator (hL : 0 < L) (hx : x ∈ Icc 0 L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 L)) (hz : x = 0 ∨ x = L → slope f L x = 0)
    (v : ℝ≥0) :
    Tendsto (fun t : ℝ =>
      ((∫ z, f (face hL (x+√t*z)) ∂gaussianReal 0 v)-f x) / t) (𝓝[>] 0)
      (𝓝 (v * half f L x : ℝ)) := by
  let μ := gaussianReal 0 v
  have hs : MemLp (id : ℝ → ℝ) 2 μ := by
    haveI : HasGaussianLaw id μ := ⟨by rw [Measure.map_id]; unfold μ; infer_instance⟩
    exact HasGaussianLaw.memLp_two
  have he : (∫ z, z^2 ∂μ) = (v:ℝ) := by
    have e := variance_eq_sub hs
    unfold μ at e
    rw [variance_id_gaussianReal] at e
    simpa [integral_id_gaussianReal,μ] using e.symm
  obtain ⟨C,hC⟩ := bounded hL hx hf hz
  have hm (t : ℝ) : Measurable (step hL f x t) := by
    have hc := hf.continuousOn.comp_continuous (continuous_face hL) (bound hL)
    have hu : Continuous (fun z => f (face hL (x+√t*z))) :=
      hc.comp (continuous_const.add (continuous_const.mul continuous_id))
    unfold step rest
    exact ((hu.measurable.sub (by fun_prop)).div (by fun_prop)).mul (by fun_prop)
  have hb (t z : ℝ) : ‖step hL f x t z‖ ≤ C * z^2 := by
    rw [step,norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
  have hlim (z : ℝ) : Tendsto (fun t => step hL f x t z) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t => √t*z) (𝓝[>] 0) (𝓝 0) := by
      have hu : Continuous (fun t => √t*z) := continuous_sqrt.mul continuous_const
      simpa [ContinuousWithinAt] using hu.continuousWithinAt (x:=0) (s:=Ioi 0)
    simpa [step,Function.comp_def] using (((limit hL hx hf hz).comp ht).mul_const (z^2))
  have hi : Integrable (fun z => C*z^2) μ := hs.integrable_sq.const_mul C
  have hu := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=step hL f x) (l:=𝓝[>] 0) (f:=fun _ => 0) _
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) hi (Eventually.of_forall hlim)
  rw [integral_zero] at hu
  have hc := hu.add_const ((v:ℝ) * half f L x)
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hn := Real.sq_sqrt ht'.le
  have hj : Integrable (step hL f x t) μ :=
    hi.mono' (hm _).aestronglyMeasurable (Eventually.of_forall (hb _))
  have h1 : Integrable (fun z : ℝ => z) μ := hs.integrable (by norm_num)
  have h2 : Integrable (fun z : ℝ => z^2) μ := hs.integrable_sq
  have e (z : ℝ) : f (face hL (x+√t*z)) = f x + (slope f L x*√t)*z +
      (half f L x*t)*z^2 + t*step hL f x t z := by
    unfold step rest
    by_cases h : z = 0
    · simp [h,fixed hL hx]
    rw [mul_pow,hn]
    field_simp
    ring
  change _ = ((∫ z, f (face hL (x+√t*z)) ∂μ)-f x) / t
  have hp : Integrable (fun z : ℝ => f x + (slope f L x*√t)*z) μ := (integrable_const (μ:=μ) (f x)).add (h1.const_mul (slope f L x*√t))
  have hq := h2.const_mul (half f L x*t)
  simp_rw [e]
  rw [integral_add (f:=fun z => f x + (slope f L x*√t)*z + (half f L x*t)*z^2) (hp.add hq) (hj.const_mul t),integral_add hp hq,
    integral_add (integrable_const _) (h1.const_mul _),integral_const,
    measureReal_univ_eq_one,one_smul,integral_const_mul,integral_const_mul,integral_const_mul,
    he,show (∫ z, z ∂μ) = (0:ℝ) from integral_id_gaussianReal]
  field_simp
  ring
end RenewableSelfRevision.WitnessAudit.Reflection
