import RenewableSelfRevision.Leak.Penalty
import RenewableSelfRevision.Airy.Tracking

/-! Portmanteau on the fixed time window. The upper estimate uses a
strictly smaller width and the lower estimate a strictly larger one.
Neither direction assumes a null boundary. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Markov Markov.Law RobinPass Nonlinear Filter Set Topology Real MeasureTheory
open scoped NNReal Classical

def empirical (T B : ℝ) (s : Set (Path Unit T)) :=
  (Q.sequenceLaw (T:=T) Y () B : Measure C(Wiener.Time T,ℝ)) (Wiener.project X T ⁻¹' s)

variable {ℓ z a A B T x r : ℝ} {F : Test}

theorem empirical_eq (B : ℝ) {s : Set (Path Unit T)} (hs : MeasurableSet s) :
    empirical T B s = ENNReal.ofReal (Q.expect (horizon T B) ()
      (fun w => if projected T B w ∈ s then (1:ℝ) else 0)) := by
  have hm := (Wiener.project_continuous X T).measurable hs
  rw [empirical,← ofReal_measureReal,← integral_indicator_one hm,sequenceLaw,distribution_integral]
  congr 1

theorem upper_weak (ht : 0 ≤ T) {s : Set (Path Unit T)} (hs : IsClosed s) :
    limsup (fun B => empirical T B s) atTop ≤ Wiener.window Leak.D T s := by
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (Q.row_invariance () () Y centered ht) (hs.preimage (Wiener.project_continuous X T))
  rw [Leak.D,← Wiener.project_window L X T,Measure.map_apply
    (Wiener.project_continuous X T).measurable hs.measurableSet]
  exact he

theorem lower_weak (ht : 0 ≤ T) {s : Set (Path Unit T)} (hs : IsOpen s) :
    Wiener.window Leak.D T s ≤ liminf (fun B => empirical T B s) atTop := by
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (Q.row_invariance () () Y centered ht) (hs.preimage (Wiener.project_continuous X T))
  rw [Leak.D,← Wiener.project_window L X T,Measure.map_apply
    (Wiener.project_continuous X T).measurable hs.measurableSet]
  exact he

theorem exponent (ht : 0 < T) (c r : ℝ) :
    Tendsto (fun B => ENNReal.ofReal (c * exp (horizon T B * (r*(B⁻¹)^2)))) atTop
      (𝓝 (ENNReal.ofReal (c * exp (T*r)))) := by
  simpa only [inv_pow,← div_eq_mul_inv,Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp (exponent_limit ht c r)

theorem Super.fixed (hf : Super F (drive ℓ z) a r) (hl : 0 ≤ ℓ)
    (hA : 0 < A) (he : A < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ T > 0, prob Leak.D (field ℓ z) (Leak.box A) T ≤ c*exp (T*r) := by
  have hc : Continuous (drive ℓ z) := by unfold drive; fun_prop
  obtain ⟨c,hc',hu⟩ := hf.uniform hc (hA.trans he)
  refine ⟨c,hc',fun T ht => ?_⟩
  obtain ⟨J,hJ,hJ'⟩ := exists_between he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c*exp (T*r)),prob,ofReal_measureReal]
  refine (measure_mono (live_inside hA hJ ℓ z T)).trans
    ((lower_weak ht.le (inside_open hl z J T)).trans ?_)
  refine (liminf_le_liminf ?_).trans_eq (exponent ht c r).liminf_eq
  filter_upwards [inside_stay hl ht.le (hA.trans hJ) hJ' z,
    tendsto_inv_atTop_zero.eventually hu] with B hB hn
  rw [empirical_eq _ (inside_open hl z J T).measurableSet]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hn _))
  apply Q.expect_mono
  intro w hw
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (hB w hw h)).elim
  · exact zero_le_one
  · exact le_rfl

theorem Sub.fixed (hf : Sub F (drive ℓ z) a r) (hl : 0 ≤ ℓ)
    (ha : 0 < a) (he : a < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ T > 0, c*exp (T*r) ≤ prob Leak.D (field ℓ z) (Leak.box A) T := by
  have hc : Continuous (drive ℓ z) := by unfold drive; fun_prop
  obtain ⟨x,hx,c,hc',hu⟩ := hf.uniform hc
  refine ⟨c,hc',fun T ht => ?_⟩
  have hg := live_closed (field_lip hl z) (G:=Leak.box A) isClosed_Icc T 0
  rw [prob,← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,ofReal_measureReal]
  refine le_trans ?_ (upper_weak ht.le hg)
  refine (exponent ht c r).limsup_eq.ge.trans (limsup_le_limsup ?_)
  filter_upwards [stay_live hl ht.le ha he hx.1 z,
    tendsto_inv_atTop_zero.eventually hu] with B hB hn
  rw [empirical_eq _ hg.measurableSet]
  refine ENNReal.ofReal_le_ofReal (le_trans (hn _) ?_)
  apply Q.expect_mono
  intro w hw
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (hB w hw h)).elim
  · exact zero_le_one
  · exact le_rfl

end RenewableSelfRevision.Airy
