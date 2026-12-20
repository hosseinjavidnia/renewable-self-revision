import RenewableSelfRevision.Wiener.Scaling
import Mathlib.MeasureTheory.Measure.Support

/-! Positive neighbourhoods survive concatenation and an exact contraction.
No Gaussian support theorem or nondegeneracy assumption is needed. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal Topology

theorem support_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {x : X}
    (hm : MeasurePreserving f μ ν) (hc : Continuous f) (hx : x ∈ μ.support) :
    f x ∈ ν.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V,hV,op,mem⟩ := mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hV)
  rw [← hm.map_eq,Measure.map_apply hm.measurable op.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hx _ (hc.continuousAt (op.mem_nhds mem))

theorem support_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure ν] {x : X} {y : Y} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (μ.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx A hA).ne'
    ((Measure.mem_support_iff_forall _).mp hy B hB).ne'

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem splice_continuous (T : ℝ≥0) : Continuous (splice (E:=E) T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [splice,ContinuousMap.coe_mk]
  fun_prop

theorem mix_continuous (r s : ℝ) : Continuous (mix (E:=E) r s) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [mix,amplify,ContinuousMap.add_apply,ContinuousMap.coe_mk]
  fun_prop

def half (w : C(ℝ≥0,E)) : C(ℝ≥0,E) := amplify (1/2) (speed 2 w)
def repeatHalf (w : C(ℝ≥0,E)) : C(ℝ≥0,E) := splice (1/2) (half w, half w)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E)

theorem support_zero_at_start {w : C(ℝ≥0,E)} (hw : w ∈ (law L).support) : w 0 = 0 :=
  Measure.support_subset_of_isClosed
    (isClosed_eq (continuous_eval_const 0) continuous_const) (starts_zero L) hw

omit [SecondCountableTopology E] in
theorem endpoint_support (v : ι → ℝ) : L v ∈ (stepLaw L 1).support := by
  refine support_image (f:=L) (μ:=Measure.pi fun _ : ι => gaussianReal 0 1)
    ⟨L.continuous.measurable,rfl⟩ L.continuous ?_
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.pi_ball _ _ hε]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  apply ne_of_gt
  have h : v i ∈ (gaussianReal 0 1).support :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).support_mono
      (by rw [Measure.support_eq_univ]; trivial)
  exact (Measure.mem_support_iff_forall _).mp h _ (Metric.ball_mem_nhds _ hε)

theorem approximate_endpoint (v : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ w ∈ (law L).support, ‖w 1 - L v‖ < ε := by
  have h := (Measure.mem_support_iff_forall _).mp (endpoint_support L v) _
    (Metric.ball_mem_nhds _ he)
  rw [← (endpoint_law L 1).map_eq,Measure.map_apply (eval_measurable _) Metric.isOpen_ball.measurableSet] at h
  obtain ⟨w,hw,hs⟩ := Measure.nonempty_inter_support_of_pos h
  exact ⟨w,hs,by simpa [Metric.mem_ball,dist_eq_norm] using hw⟩

variable [CompleteSpace E]

def a : ℝ := (Real.sqrt 2)⁻¹
theorem a_sq : a^2 = 1/2 := by rw [a,inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem zero_supported : (0 : C(ℝ≥0,E)) ∈ (law L).support := by
  obtain ⟨w,hw⟩ := Measure.nonempty_support (μ:=law L) (by exact NeZero.ne _)
  have cond : a^2+(-a)^2=1 := by rw [neg_sq,a_sq]; norm_num
  have m := support_image (mix_law L cond) (mix_continuous ..) (support_pair hw hw)
  have e : mix a (-a) (w,w) = 0 := by ext t; simp [mix,amplify]
  rwa [e] at m

theorem half_supported {w : C(ℝ≥0,E)} (hw : w ∈ (law L).support) :
    half w ∈ (law L).support := by
  have c : Continuous (amplify (E:=E) a ∘ speed 2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [Function.comp_apply,amplify,speed,ContinuousMap.coe_mk]
    fun_prop
  have z : MeasurePreserving (amplify a ∘ speed 2) (law L) (law L) := by
    simpa [a] using rescale_law L (a:=2) (by norm_num)
  have d := support_image z c hw
  have cond : a^2+a^2=1 := by rw [a_sq]; norm_num
  have p := support_image (mix_law L cond) (mix_continuous ..)
      (support_pair d (zero_supported L))
  have e : mix a a ((amplify a ∘ speed 2) w,0) = half w := by
    ext t
    simp [half,mix,amplify,smul_smul,← sq,a_sq]
  rwa [e] at p

theorem repeat_supported {w : C(ℝ≥0,E)} (hw : w ∈ (law L).support) :
    repeatHalf w ∈ (law L).support :=
  support_image (f:=splice (1/2)) (x:=(half w,half w)) (splice_law L _) (splice_continuous _) (support_pair (half_supported L hw)
    (half_supported L hw))

end RenewableSelfRevision.Wiener
