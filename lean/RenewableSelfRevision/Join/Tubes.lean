import RenewableSelfRevision.Join.Suffix
import RenewableSelfRevision.Lower.Transfer

/-! A uniform amount of Wiener mass follows the required closing chord
and gains at least half the norm of the price in terminal log weight. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient LogConcave Wiener MeasureTheory Set
open scoped NNReal InnerProductSpace
variable {ι I F E V : Type*} [Fintype I] [Fintype F] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (J : E →L[ℝ] V)
  {T δ : ℝ}

omit [InnerProductSpace ℝ E] in
@[fun_prop] theorem centered_continuous (T : ℝ) : Continuous (centered T (E:=E)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [centered,ContinuousMap.coe_mk]
  fun_prop

@[fun_prop] theorem segment_continuous : Continuous (Wiener.segment (E:=E)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Wiener.segment,Wiener.restrictPath,timePoint,
    Wiener.line,ContinuousMap.coe_mk]
  fun_prop

theorem radius (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : E, ∀ v : C(ℝ≥0,E), centered 1 v ∈ Metric.ball (segment l) r →
      follows R δ l v ∧ ‖J (v 1 - v 0) - J l‖ ≤ 1/2 := by
  obtain ⟨d,hp,h⟩ := uniform_radius R (show 0 < δ/4 by positivity)
  have he : ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, dist x 0 < ε → dist (J x) (J 0) < 1/2 :=
    Metric.continuous_iff.mp J.continuous 0 _ (by norm_num)
  obtain ⟨ε,hε,hJ⟩ := he
  refine ⟨min d ε,lt_min hp hε,?_⟩
  intro l v hv
  have ht (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖v t.toNNReal - v 0 - t • l‖ < min d ε := by
    have hh := (ContinuousMap.dist_lt_iff (lt_min hp hε)).mp
      (Metric.mem_ball.mp hv) ⟨t,ht⟩
    rw [dist_eq_norm] at hh
    exact hh
  constructor
  · intro t h' k
    have e := h _ ((ht t h').le.trans (min_le_left _ _)) k
    simpa [uses,map_sub,map_smul] using e
  · have hh := (ht 1 (right_mem_Icc.mpr zero_le_one)).trans_le (min_le_right _ _)
    simp only [Real.toNNReal_one,one_smul] at hh
    have e := hJ (v 1 - v 0 - l) (by rwa [dist_zero_right])
    rw [map_zero J,dist_zero_right,map_sub J] at e
    exact e.le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
omit [InnerProductSpace ℝ E] in
theorem centered_measurable (T : ℝ) : Measurable (centered T (E:=E)) :=
  (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr fun _ =>
    (eval_measurable _).sub (eval_measurable _)

theorem centered_law (T : ℝ) :
    MeasurePreserving (centered T) (law L) (window L T) := by
  refine ⟨centered_measurable _,Measure.map_congr ?_⟩
  filter_upwards [starts_zero L] with w hw
  exact centered_eq w hw

theorem support_ae (T : ℝ) :
    ∀ᵐ w ∂law L, w T.toNNReal - w 0 ∈ LinearMap.range L.toLinearMap := by
  have he : MeasurableSet {w : C(ℝ≥0,E) | w T.toNNReal - w 0 ∈ LinearMap.range L.toLinearMap} :=
    (LinearMap.range L.toLinearMap).closed_of_finiteDimensional.measurableSet.preimage
      ((eval_measurable _).sub (eval_measurable _))
  apply (ae_map_iff (path_measurable L).aemeasurable he).mpr
  exact Filter.Eventually.of_forall fun ω => ⟨driver 0 T.toNNReal ω,(process_increment L _ _ ω).symm⟩

variable [CompleteSpace E]

theorem uniform_tubes (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ι → ℝ, ‖a‖ ≤ C →
      c ≤ (law L).real (centered 1 ⁻¹' Metric.ball (segment (L a)) r) := by
  have hc := (isCompact_closedBall (0 : ι → ℝ) C).image
    (segment_continuous.comp L.continuous)
  obtain ⟨c,hc',h⟩ := compact_tube_mass (window L 1) hc hr (by
    rintro _ ⟨a,_,rfl⟩
    exact ball_pos L a (half_pos hr))
  refine ⟨c,hc',fun a ha => ?_⟩
  rw [Measure.real,← Measure.map_apply (centered_measurable 1) Metric.isOpen_ball.measurableSet,
    (centered_law L 1).map_eq]
  exact h _ ⟨a,by simpa [Metric.mem_closedBall] using ha,rfl⟩

theorem uniform_closing (hd : 0 < δ) (hclose : Closing R L J) :
    ∃ c : ℝ, 0 < c ∧ ∀ η ∈ offsets R L, ‖η‖ ≤ 2 → ∀ z : V,
    ∃ (l : E) (D : Set C(ℝ≥0,E)), forced R l = η ∧ (∀ j, R (.inr j) l < -3) ∧
      MeasurableSet D ∧ c ≤ (law L).real D ∧ ∀ v ∈ D,
        follows R δ l v ∧ ‖z‖/2 ≤ ⟪z,J (v 1 - v 0)⟫_ℝ := by
  obtain ⟨C,hC⟩ := hclose
  obtain ⟨r,hr,h⟩ := radius R J hd
  obtain ⟨c,hc,hc'⟩ := uniform_tubes L C hr
  refine ⟨c,hc,?_⟩
  intro η hη hη' z
  obtain ⟨a,ha,ha',hca,hb⟩ := hC η hη hη' z
  refine ⟨L a,_,ha,ha', (centered_measurable 1) Metric.isOpen_ball.measurableSet,
    hc' a hca,fun v hv => ?_⟩
  exact ⟨(h _ v hv).1,hb _ (h _ v hv).2⟩

end RenewableSelfRevision.Join
