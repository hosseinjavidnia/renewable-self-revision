import RenewableSelfRevision.Coefficient.CommonStart
import RenewableSelfRevision.Coefficient.Transfer
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform mass of closing tubes, independent suffixes, and a common starting section

A suffix need only be shown to exist for each accepted prefix. The proof uses Fubini
on the actual return event and does not require choosing a measurable family of chords.
-/

namespace RenewableSelfRevision.Coefficient
open Filter MeasureTheory Topology
open scoped InnerProductSpace

/-- Uniform open-tube mass from pointwise positivity on a compact family of chords. -/
theorem compact_tube_mass {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] {K : Set B} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) (hpos : ∀ b ∈ K, 0 < ν.real (Metric.ball b (r / 2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ K, c ≤ ν.real (Metric.ball b r) := by
  classical
  have hh := half_pos hr
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun b : K => Metric.ball b.val (r / 2)) (fun _ => Metric.isOpen_ball)
    (fun b hb => Set.mem_iUnion.mpr ⟨⟨b, hb⟩, Metric.mem_ball_self hh⟩)
  have he (t : Finset K) :
      ∃ c : ℝ, 0 < c ∧ ∀ b ∈ t, c ≤ ν.real (Metric.ball b.val (r / 2)) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert b t _ ih =>
      obtain ⟨c, hc, hct⟩ := ih
      refine ⟨min c (ν.real (Metric.ball b.val (r / 2))),
        lt_min hc (hpos b.val b.property), fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | hat
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hct a hat)
  obtain ⟨c, hc, hcs⟩ := he s
  refine ⟨c, hc, fun b hb => ?_⟩
  obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp (hs hb)
  refine (hcs _ ha).trans (measureReal_mono ?_)
  intro p hp
  rw [Metric.mem_ball] at hp hba ⊢
  exact (dist_triangle p a.val b).trans_lt (by rw [dist_comm a.val b]; linarith)

section Product

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Fubini bound from a suffix event of mass at least c after each positive-weight prefix. -/
theorem prefix_suffix_lower {f : A → ℝ} {g : A × B → ℝ}
    (hfi : Integrable f μ) (hgi : Integrable g (μ.prod ν)) (hgn : ∀ p, 0 ≤ g p)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hreturn : ∀ a, 0 < f a → ∃ E : Set B, MeasurableSet E ∧
      c ≤ ν.real E ∧ ∀ u ∈ E, b * f a ≤ g (a, u)) :
    c * b * (∫ a, f a ∂μ) ≤ ∫ p, g p ∂(μ.prod ν) := by
  rw [integral_prod g hgi, ← integral_const_mul]
  refine integral_mono_ae (hfi.const_mul _) hgi.integral_prod_left ?_
  filter_upwards [hgi.prod_right_ae] with a ha
  by_cases h : 0 < f a
  · obtain ⟨E, hE, hν, he⟩ := hreturn a h
    have hu : E.indicator (fun _ => b * f a) ≤ (fun u => g (a, u)) := by
      intro u
      by_cases hm : u ∈ E
      · rw [Set.indicator_of_mem hm]
        exact he u hm
      · rw [Set.indicator_of_notMem hm]
        exact hgn _
    have hi := integral_mono ((integrable_const _).indicator hE) ha hu
    rw [integral_indicator_const _ hE, smul_eq_mul] at hi
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hν (mul_nonneg hb h.le)).trans hi
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hb) (le_of_not_gt h)).trans
      (integral_nonneg fun u => hgn (a, u))

end Product


section Closing

variable {X Y V A B : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace A] [PseudoMetricSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Joint lower weight from real log moments on an interior set of starts, compact suffix
chords, and a deterministic tube inclusion with the specified projected mark gain.
Here x is the small permissible offset of the artificial block start and y its center. -/
theorem common_return_lower
    {D : Set Y} (hD : IsCompact D) {f : Y → V → ℝ}
    (hs : ∀ z, UpperSemicontinuous fun y : D => f y.val z)
    (hc : ∀ z, ConcaveOn ℝ D (fun y => f y z))
    (hv : ∀ y ∈ D, ConvexOn ℝ Set.univ (f y))
    {M : ℝ} (hm : ∀ z, ∃ y ∈ D, M ≤ f y z)
    (P : Set (Y × A)) (H : A → V)
    (hpi : ∀ y ∈ D, ∀ z, Integrable (returnWeight P H y z) μ)
    (hprefix : ∀ y ∈ D, ∀ z, Real.exp (f y z) ≤ ∫ a, returnWeight P H y z a ∂μ)
    (G : Y → Set (X × (A × B))) (J : A × B → V)
    (hgi : ∀ y ∈ D, ∀ x z, Integrable (returnWeight (G y) J x z) (μ.prod ν))
    {K : Set B} {r c : ℝ} (hcp : 0 < c)
    (hcK : ∀ b ∈ K, c ≤ ν.real (Metric.ball b r))
    (htube : ∀ y ∈ D, ∀ x z a, (y, a) ∈ P → ∃ b ∈ K, ∀ u ∈ Metric.ball b r,
      (x, (a, u)) ∈ G y ∧ ⟪z, H a⟫_ℝ + ‖z‖ / 2 ≤ ⟪z, J (a, u)⟫_ℝ) :
    ∃ y ∈ D, ∀ x z, c * Real.exp M * Real.exp (‖z‖ / 2) ≤
      ∫ p, returnWeight (G y) J x z p ∂(μ.prod ν) := by
  obtain ⟨y, hy, hyz⟩ := common_start hD hs hc hv hm
  refine ⟨y, hy, fun x z => ?_⟩
  have hb : Real.exp M ≤ ∫ a, returnWeight P H y z a ∂μ :=
    (Real.exp_le_exp.mpr (hyz z)).trans (hprefix y hy z)
  have hnn : ∀ p, 0 ≤ returnWeight (G y) J x z p :=
    fun p => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hcp.le (Real.exp_nonneg _))).trans ?_
  refine prefix_suffix_lower (hpi y hy z) (hgi y hy x z) hnn hcp.le (Real.exp_nonneg _)
    (fun a ha => ?_)
  have haP : (y, a) ∈ P := by
    by_contra hn
    rw [returnWeight, Set.indicator_of_notMem hn] at ha
    exact lt_irrefl _ ha
  obtain ⟨b, hbK, hb'⟩ := htube y hy x z a haP
  refine ⟨Metric.ball b r, Metric.isOpen_ball.measurableSet, hcK b hbK, fun u hu => ?_⟩
  obtain ⟨hacc, hgain⟩ := hb' u hu
  rw [returnWeight, returnWeight, Set.indicator_of_mem haP, Set.indicator_of_mem hacc,
    mul_comm, ← Real.exp_add, Real.exp_le_exp]
  exact hgain

end Closing

end RenewableSelfRevision.Coefficient

