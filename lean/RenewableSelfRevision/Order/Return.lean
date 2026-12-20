import RenewableSelfRevision.Order.Endpoint

/-!
# Uniform returns of the endpoint to a small ball

The finite-dimensional carrier is the range of the Gaussian driver.
Positive-mass paths have every cumulative corrected increment in this range.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology
open scoped NNReal Classical

variable {S A E : Type*} [Fintype S] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (o : S) {M : S → A → E} {K : ℝ}

abbrev carrier (M : S → A → E) := LinearMap.range (Q.driver o M).toLinearMap

theorem step_mem (M : S → A → E) (i : S) (a : A) (ha : 0 < Q.p i a) :
    M i a ∈ carrier Q o M := by
  let c := Real.sqrt (Q.weight o i * Q.p i a)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (Q.weight_pos o i) ha)
  refine ⟨c⁻¹ • (Pi.single (i,a) 1 : S × A → ℝ), ?_⟩
  change Q.driver o M _ = _
  rw [map_smul,Q.driver_single]
  exact inv_smul_smul₀ hc.ne' _

theorem path_mem (M : S → A → E) {i : S} {w : List A} (hw : Q.admissible i w) :
    Q.accumulated M i w ∈ carrier Q o M := by
  induction w generalizing i with
  | nil => exact Submodule.zero_mem _
  | cons a w ih => exact Submodule.add_mem _ (step_mem Q o M i a hw.1) (ih hw.2)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem final_open (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ carrier Q o M) (hu' : x ∈ U) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ᶠ B : ℝ in atTop, ∀ i,
      p ≤ Q.probability (horizon 1 B) i (fun w => finalScale Q M i B w ∈ U) := by
  obtain ⟨v,rfl⟩ := hx
  let ν := Wiener.stepLaw (Q.driver o M) 1
  have hp : 0 < ν U := (Measure.mem_support_iff_forall _).mp
    (Wiener.endpoint_support _ v) U (hu.mem_nhds hu')
  have hp' : 0 < ν.real U := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨p,hp₀,hp₁⟩ := exists_between hp'
  refine ⟨p,hp₀,hp₁.trans_le measureReal_le_one,eventually_all.mpr fun i => ?_⟩
  have HH := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (final_convergence Q o hm hk i) hu
  have HH' : ENNReal.ofReal p < ν U :=
    (ENNReal.ofReal_lt_iff_lt_toReal hp₀.le (measure_ne_top _ _)).mpr hp₁
  filter_upwards [eventually_lt_of_lt_liminf (HH'.trans_le HH)] with B hb
  rw [← final_probability Q M i B hu.measurableSet]
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hp₀.le (measure_ne_top _ _)).mp hb).le

theorem final_return (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ᶠ B : ℝ in atTop, ∀ i, ∀ x ∈ carrier Q o M, ‖x‖ ≤ 1 →
      p ≤ Q.probability (horizon 1 B) i (fun w => ‖x + finalScale Q M i B w‖ ≤ 1) := by
  let D := (carrier Q o M : Set E) ∩ Metric.closedBall 0 1
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_left
    (carrier Q o M).closed_of_finiteDimensional
  have h (x : D) := final_open Q o hm hk (Metric.isOpen_ball (ε := 1/2))
    ((carrier Q o M).neg_mem x.property.1) (Metric.mem_ball_self (by norm_num))
  choose p hp h1 ht using h
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover (fun x : D => Metric.ball x.val (1/2))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (by norm_num)⟩)
  have hmin (d : Finset D) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ d, c ≤ p x := by
    induction d using Finset.induction_on with
    | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
    | @insert a d _ ih =>
      obtain ⟨c,hc,hc₁,hh⟩ := ih
      refine ⟨min c (p a),lt_min hc (hp _),(min_le_left _ _).trans hc₁,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hh x hx)
  obtain ⟨c,hc,hc₁,hh⟩ := hmin s
  refine ⟨c,hc,hc₁,?_⟩
  filter_upwards [eventually_all_finite s.finite_toSet |>.mpr (fun x _ => ht x)] with B hb
  intro i x hx hx'
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs (show x ∈ D from ⟨hx,by simpa using hx'⟩))
  refine ((hh _ hy).trans (hb y hy i)).trans (Q.probability_mono ?_)
  intro w _ hw
  rw [Metric.mem_ball, dist_eq_norm] at hy' hw
  rw [show x + finalScale Q M i B w =
    (x - y.val) + (finalScale Q M i B w - (-y.val)) by abel]
  exact (norm_add_le _ _).trans (by linarith)

end RenewableSelfRevision.Order
