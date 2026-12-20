import RenewableSelfRevision.Coefficient.WeightedLimit
import RenewableSelfRevision.Coefficient.BlockTilt

/-!
# From a weak limit and a repeatable open event to constrained exponential block mass

The scale parameter is a sequence index. Both the actual state space and the finite
block alphabet may depend on the scale. The full block count goes to infinity at each
fixed scale. Starts and prices are selected uniformly before that time limit.
-/

namespace RenewableSelfRevision.Coefficient
open Filter MeasureTheory Topology
open scoped InnerProductSpace

variable {X Ω V Mode : Type*} [TopologicalSpace X] [CompactSpace X]
  [FirstCountableTopology X] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Finite Mode] {μ : ProbabilityMeasure Ω} {μn : ℕ → Mode → ProbabilityMeasure Ω}

/-- Limiting weight of a price on a jointly open block event.
The path functional J reads the scaled corrected projected mark at the endpoint. -/
noncomputable def returnWeight (G : Set (X × Ω)) (J : Ω → V) (x : X) (z : V) (ω : Ω) : ℝ :=
  G.indicator (fun p => Real.exp ⟪z, J p.2⟫_ℝ) (x, ω)

theorem compact_price_transfer (hμ : ∀ i, Tendsto (fun n => μn n i) atTop (𝓝 μ))
    {G : Set (X × Ω)} (hG : IsOpen G) {J : Ω → V} (hJ : Continuous J)
    (hi : ∀ x z, Integrable (returnWeight G J x z) (μ : Measure Ω))
    (hin : ∀ n i x z, Integrable (returnWeight G J x z) (μn n i : Measure Ω))
    {P : Set V} (hP : IsCompact P) {m : ℝ} (hm : 0 ≤ m)
    (hlower : ∀ x, ∀ z ∈ P, m < ∫ ω, returnWeight G J x z ω ∂(μ : Measure Ω)) :
    ∀ᶠ n in atTop, ∀ i x, ∀ z ∈ P,
      m < ∫ ω, returnWeight G J x z ω ∂(μn n i : Measure Ω) := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let A : Set ((X × P) × Ω) := (fun p => (p.1.1, p.2)) ⁻¹' G
  let W (p : (X × P) × Ω) := Real.exp ⟪p.1.2.val, J p.2⟫_ℝ
  have ha : IsOpen A := hG.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hw : Continuous W := Real.continuous_exp.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inner
      (hJ.comp continuous_snd))
  have hnn : ∀ p, 0 ≤ A.indicator W p := fun p => Set.indicator_nonneg
    (fun _ _ => Real.exp_nonneg _) p
  have hsc := open_weight_lowerSemicontinuous ha hw (fun _ => Real.exp_nonneg _)
  have he (y : X × P) (ω : Ω) :
      A.indicator W (y, ω) = returnWeight G J y.1 y.2.val ω := by
    by_cases h : (y.1, ω) ∈ G <;> simp [returnWeight, A, W, h]
  rw [eventually_all]
  intro i
  have h := uniform_weighted_lower (hμ i) hsc hnn
    (fun y => by simpa only [he] using hi y.1 y.2.val)
    (fun n y => by simpa only [he] using hin n i y.1 y.2.val) hm
    (fun y => by simpa only [he] using hlower y.1 y.2.val y.2.property)
  filter_upwards [h] with n hn x z hz
  simpa only [he] using hn (x, ⟨z, hz⟩)


variable [FiniteDimensional ℝ V]

/-- At each sufficiently large scale, and at every positive empirical tolerance, the
lower mass bound holds for every sufficiently long concatenation. The threshold block
count may depend on the scale and tolerance. No exchange of limits is used. -/
theorem repeated_blocks_from_weak_limit
    (hμ : ∀ i, Tendsto (fun n => μn n i) atTop (𝓝 μ))
    {G : Set (X × Ω)} (hG : IsOpen G) {J : Ω → V} (hJ : Continuous J)
    (hi : ∀ x z, Integrable (returnWeight G J x z) (μ : Measure Ω))
    (hin : ∀ n i x z, Integrable (returnWeight G J x z) (μn n i : Measure Ω))
    {c : ℝ} (hc : 0 < c)
    (hreturn : ∀ x z, c * Real.exp (‖z‖ / 2) ≤ ∫ ω, returnWeight G J x z ω ∂(μ : Measure Ω))
    {S A : ℕ → Type*} [∀ n, Fintype (A n)]
    (step : ∀ n, S n → A n → S n) (q : ∀ n, S n → A n → ℝ)
    (H : ∀ n, S n → A n → V) (offset : ∀ n, S n → X) (mode : ∀ n, S n → Mode)
    (hq : ∀ n s i, 0 ≤ q n s i) (hunit : ∀ n s, blockMass (q n s) (H n s) 0 ≤ 1)
    (hK : ∀ n, ∃ K : ℝ, ∀ s i, ‖H n s i‖ ≤ K)
    (happrox : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s z, ‖z‖ ≤ R →
        (∫ ω, returnWeight G J (offset n s) z ω ∂(μn n (mode n s) : Measure Ω)) - ε ≤
          blockMass (q n s) (H n s) z) :
    ∀ᶠ n in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ s,
      (c / 2 * Real.exp (-η)) ^ k / 2 ≤ windowMass (step n) (q n) (H n) (k * η) k s 0 := by
  let R := 4 / c
  have hR : 0 < R := div_pos (by norm_num) hc
  have hbig : 2 < c * Real.exp (R / 2) := calc
    2 < 2 + c := lt_add_of_pos_right _ hc
    _ = c * (R / 2 + 1) := by
      unfold R
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le
  have hball := compact_price_transfer hμ hG hJ hi hin (isCompact_closedBall (0 : V) R)
    (m := 3 * c / 4) (by linarith) (by
      intro x z _
      have h1 := Real.one_le_exp_iff.mpr (div_nonneg (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 2))
      exact lt_of_lt_of_le (by nlinarith) (hreturn x z))
  have hsphere := compact_price_transfer hμ hG hJ hi hin (isCompact_sphere (0 : V) R)
    (m := 2) (by norm_num) (by
      intro x z hz
      have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
      exact lt_of_lt_of_le (by rwa [hz']) (hreturn x z))
  let ε := min (c / 4) 1
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  filter_upwards [hball, hsphere, happrox R hR ε hε] with n hn hn' happ
  intro η hη
  obtain ⟨K, hkn⟩ := hK n
  apply CenteredControl.repeated_blocks_lower (step n) (q n) (H n) (hq n) hkn hR
    (m := c / 2) (by linarith) hη
  · intro s z hz
    have hu := hn (mode n s) (offset n s) z (by simpa [Metric.mem_closedBall] using hz)
    exact le_trans (by linarith [show ε ≤ c / 4 from min_le_left _ _]) (happ s z hz)
  · intro s z hz
    have hu := hn' (mode n s) (offset n s) z (by simpa [Metric.mem_sphere] using hz)
    exact lt_of_lt_of_le (by linarith [show ε ≤ 1 from min_le_right _ _, hunit n s])
      (happ s z hz.le)

end RenewableSelfRevision.Coefficient
