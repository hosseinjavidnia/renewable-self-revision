import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Semicontinuous
import Mathlib.Tactic.Linarith

/-!
# Weighted weak limits with varying start and price parameters

A moving open-section bound and a layer-cake argument allow an unbounded nonnegative
lower semicontinuous weight. The lower bound is uniform on a compact parameter space.
-/

namespace RenewableSelfRevision.Coefficient
open Filter MeasureTheory Topology

variable {X Ω : Type*} [TopologicalSpace X] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
  {μ : ProbabilityMeasure Ω} {μn : ℕ → ProbabilityMeasure Ω}

/-- Portmanteau for a section of a jointly open set and a moving parameter. -/
theorem moving_open_lower (hμ : Tendsto μn atTop (𝓝 μ)) {x : X} {xn : ℕ → X}
    (hx : Tendsto xn atTop (𝓝 x)) {G : Set (X × Ω)} (hG : IsOpen G) :
    (μ : Measure Ω) {ω | (x, ω) ∈ G} ≤
      liminf (fun n => (μn n : Measure Ω) {ω | (xn n, ω) ∈ G}) atTop := by
  let U (k : ℕ) := interior (⋂ n ≥ k, {ω | (xn n, ω) ∈ G})
  have hU : Monotone U := by
    intro k j hkj
    refine interior_mono fun ω hω => Set.mem_iInter₂.mpr fun n hn => ?_
    exact Set.mem_iInter₂.mp hω n (hkj.trans hn)
  have hcover : {ω | (x, ω) ∈ G} ⊆ ⋃ k, U k := by
    intro ω hω
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds hω)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hx.eventually hA)
    refine Set.mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset hB fun a ha => Set.mem_iInter₂.mpr ?_
    exact fun n hn => hAB ⟨hk n hn, ha⟩
  refine (measure_mono hcover).trans ?_
  rw [hU.measure_iUnion]
  apply iSup_le
  intro k
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (show IsOpen (U k) from isOpen_interior)).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact measure_mono fun ω hω => Set.mem_iInter₂.mp (interior_subset hω) n hn

/-- An unbounded nonnegative lower semicontinuous function may depend on the moving
parameter. No upper tail condition is needed in this direction. -/
theorem moving_lintegral_lower (hμ : Tendsto μn atTop (𝓝 μ)) {x : X} {xn : ℕ → X}
    (hx : Tendsto xn atTop (𝓝 x)) {f : X × Ω → ℝ}
    (hf : LowerSemicontinuous f) (hnn : ∀ p, 0 ≤ f p) :
    (∫⁻ ω, ENNReal.ofReal (f (x, ω)) ∂(μ : Measure Ω)) ≤
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f (xn n, ω)) ∂(μn n : Measure Ω)) atTop := by
  have he (y : X) (ν : Measure Ω) :
      (∫⁻ ω, ENNReal.ofReal (f (y, ω)) ∂ν) =
        ∫⁻ t : ℝ in Set.Ioi 0, ν {ω | t < f (y, ω)} := by
    have hc : Continuous (fun ω : Ω => (y, ω)) := continuous_const.prodMk continuous_id
    exact lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun ω => hnn (y, ω))
      (hf.comp_continuous hc).measurable.aemeasurable
  simp_rw [he]
  refine le_trans (b := ∫⁻ t : ℝ in Set.Ioi 0, liminf
    (fun n => (μn n : Measure Ω) {ω | t < f (xn n, ω)}) atTop) ?_ ?_
  · exact lintegral_mono fun t => moving_open_lower hμ hx (hf.isOpen_preimage t)
  · apply lintegral_liminf_le
    exact fun n => Antitone.measurable fun _ _ hle =>
      measure_mono fun _ hw => lt_of_le_of_lt hle hw


section Compact
variable [CompactSpace X] [FirstCountableTopology X]

/-- Every strict common lower bound for the limiting integrals transfers uniformly to
the finite approximations. The parameter space may include starts and a closed price ball. -/
theorem uniform_weighted_lower (hμ : Tendsto μn atTop (𝓝 μ)) {f : X × Ω → ℝ}
    (hf : LowerSemicontinuous f) (hnn : ∀ p, 0 ≤ f p)
    (hi : ∀ x, Integrable (fun ω => f (x, ω)) (μ : Measure Ω))
    (hin : ∀ n x, Integrable (fun ω => f (x, ω)) (μn n : Measure Ω))
    {m : ℝ} (hm : 0 ≤ m) (hlower : ∀ x, m < ∫ ω, f (x, ω) ∂(μ : Measure Ω)) :
    ∀ᶠ n in atTop, ∀ x, m < ∫ ω, f (x, ω) ∂(μn n : Measure Ω) := by
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  choose n hn u hu using h
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  have hn' : Tendsto (n ∘ φ) atTop atTop :=
    tendsto_atTop_mono hn tendsto_id |>.comp hφ.tendsto_atTop
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hm.trans_lt (hlower x))).mpr (hlower x)
  rw [ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ fun ω => hnn (x, ω))] at hlt
  have hupp := moving_lintegral_lower (hμ.comp hn') hlim hf hnn
  apply (hlt.trans_le hupp).not_ge
  refine le_trans (b := liminf (fun _ : ℕ => ENNReal.ofReal m) atTop) ?_ (liminf_const _).le
  refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
  have he := ENNReal.ofReal_le_ofReal (hu (φ k))
  rw [ofReal_integral_eq_lintegral_ofReal (hin _ _) (ae_of_all _ fun ω => hnn (_, ω))] at he
  exact he
end Compact

/-- An open event with a continuous positive exponential weight satisfies the joint
lower semicontinuity required by the weighted transfer theorem. -/
theorem open_weight_lowerSemicontinuous {T : Type*} [TopologicalSpace T] {G : Set T} (hG : IsOpen G)
    {w : T → ℝ} (hw : Continuous w) (hnn : ∀ p, 0 ≤ w p) :
    LowerSemicontinuous (G.indicator w) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases ht : t < 0
  · have he : G.indicator w ⁻¹' Set.Ioi t = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases hp : p ∈ G
      · rw [Set.indicator_of_mem hp]
        exact ht.trans_le (hnn _)
      · rw [Set.indicator_of_notMem hp]
        exact ht
    rw [he]
    exact isOpen_univ
  · have he : G.indicator w ⁻¹' Set.Ioi t = G ∩ w ⁻¹' Set.Ioi t := by
      ext p
      by_cases hp : p ∈ G <;> simp [hp, ht]
    rw [he]
    exact hG.inter (isOpen_Ioi.preimage hw)


/-- A closed event times a continuous nonnegative weight is upper semicontinuous. -/
theorem closed_weight_upperSemicontinuous {T : Type*} [TopologicalSpace T]
    {G : Set T} (hG : IsClosed G) {w : T → ℝ} (hw : Continuous w)
    (hnn : ∀ p, 0 ≤ w p) : UpperSemicontinuous (G.indicator w) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases ht : 0 < t
  · have he : G.indicator w ⁻¹' Set.Iio t = Gᶜ ∪ w ⁻¹' Set.Iio t := by
      ext p
      by_cases hp : p ∈ G <;> simp [hp, ht]
    exact he ▸ hG.isOpen_compl.union (isOpen_Iio.preimage hw)
  · have he : G.indicator w ⁻¹' Set.Iio t = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iio, Set.notMem_empty, iff_false]
      by_cases hp : p ∈ G
      · rw [Set.indicator_of_mem hp]
        exact ((le_of_not_gt ht).trans (hnn _)).not_gt
      · rw [Set.indicator_of_notMem hp]
        exact ht
    rw [he]
    exact isOpen_empty

/-- Lower-transfer version for a single convergent sequence of parameters. -/
theorem moving_weighted_lower (hμ : Tendsto μn atTop (𝓝 μ)) {x : X} {xn : ℕ → X}
    (hx : Tendsto xn atTop (𝓝 x)) {f : X × Ω → ℝ}
    (hf : LowerSemicontinuous f) (hnn : ∀ p, 0 ≤ f p)
    (hi : Integrable (fun ω => f (x, ω)) (μ : Measure Ω))
    (hin : ∀ n, Integrable (fun ω => f (xn n, ω)) (μn n : Measure Ω))
    {m : ℝ} (hm : 0 ≤ m) (hlower : m < ∫ ω, f (x, ω) ∂(μ : Measure Ω)) :
    ∀ᶠ n in atTop, m < ∫ ω, f (xn n, ω) ∂(μn n : Measure Ω) := by
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hm.trans_lt hlower)).mpr hlower
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => hnn (x, ω))] at hlt
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le (moving_lintegral_lower hμ hx hf hnn))]
    with n hn
  by_contra! h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal (hin n) (ae_of_all _ fun ω => hnn (xn n, ω))] at he
  exact hn.not_ge he

/-- The upper transfer uses a uniform second-moment bound. A parameter may represent a
vanishing enlargement of the admissible region as well as a moving initial condition. -/
theorem moving_weighted_upper (hμ : Tendsto μn atTop (𝓝 μ)) {x : X} {xn : ℕ → X}
    (hx : Tendsto xn atTop (𝓝 x)) {f : X × Ω → ℝ}
    (hf : UpperSemicontinuous f) (hnn : ∀ p, 0 ≤ f p)
    (hi : Integrable (fun ω => f (x, ω)) (μ : Measure Ω))
    (hin : ∀ n, Integrable (fun ω => f (xn n, ω)) (μn n : Measure Ω))
    (hsq : ∀ n, Integrable (fun ω => f (xn n, ω) ^ 2) (μn n : Measure Ω))
    {K : ℝ} (hK : ∀ n, (∫ ω, f (xn n, ω) ^ 2 ∂(μn n : Measure Ω)) ≤ K)
    {M : ℝ} (hupper : (∫ ω, f (x, ω) ∂(μ : Measure Ω)) < M) :
    ∀ᶠ n in atTop, (∫ ω, f (xn n, ω) ∂(μn n : Measure Ω)) < M := by
  obtain ⟨b, hab, hbm⟩ := exists_between hupper
  have hb : 0 < b := (integral_nonneg (fun ω => hnn (x, ω))).trans_lt hab
  obtain ⟨C, hC⟩ := exists_gt (max b (K / (M - b)))
  have hbc := (le_max_left _ _).trans_lt hC
  have hCp : 0 < C := hb.trans hbc
  have htail : K / C < M - b := by
    have hu := (div_lt_iff₀ (sub_pos.mpr hbm)).mp ((le_max_right _ _).trans_lt hC)
    exact (div_lt_iff₀ hCp).mpr (by rwa [mul_comm])
  let g (p : X × Ω) := max 0 (C - f p)
  have hg : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    by_cases ht : t < 0
    · have he : g ⁻¹' Set.Ioi t = Set.univ := Set.eq_univ_of_forall fun p =>
        ht.trans_le (le_max_left _ _)
      rw [he]
      exact isOpen_univ
    · have he : g ⁻¹' Set.Ioi t = f ⁻¹' Set.Iio (C - t) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, g, lt_max_iff,
          ht, false_or]
        constructor <;> intro h <;> linarith
      rw [he]
      exact hf.isOpen_preimage _
  have hgn (p) : 0 ≤ g p := le_max_left _ _
  have hgi (y : X) (ν : ProbabilityMeasure Ω) :
      Integrable (fun ω => g (y, ω)) (ν : Measure Ω) := by
    have hc : Continuous (fun ω : Ω => (y, ω)) := continuous_const.prodMk continuous_id
    refine (integrable_const C).mono' (hg.comp_continuous hc).measurable.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hgn _)]
    exact max_le hCp.le (sub_le_self _ (hnn _))
  have hlow : C - b < ∫ ω, g (x, ω) ∂(μ : Measure Ω) := by
    have hh := integral_mono ((integrable_const C).sub hi) (hgi x μ)
      (fun ω => le_max_right _ _)
    simp only [Pi.sub_apply, integral_sub (integrable_const C) hi, integral_const,
      measureReal_univ_eq_one, one_smul] at hh
    exact (sub_lt_sub_left hab C).trans_le hh
  filter_upwards [moving_weighted_lower hμ hx hg hgn (hgi x μ) (fun n => hgi _ _)
    (sub_nonneg.mpr hbc.le) hlow] with n hn
  have hcomp (ω : Ω) : f (xn n, ω) ≤ C - g (xn n, ω) + f (xn n, ω) ^ 2 / C := by
    unfold g
    by_cases h : f (xn n, ω) ≤ C
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith [div_nonneg (sq_nonneg (f (xn n, ω))) hCp.le]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), sub_zero]
      have hmul : f (xn n, ω) ≤ f (xn n, ω) ^ 2 / C :=
        (le_div_iff₀ hCp).mpr (by nlinarith [hnn (xn n, ω)])
      linarith
  have hg' := hgi (xn n) (μn n)
  have hu := integral_mono (hin n) (((integrable_const C).sub hg').add ((hsq n).div_const C))
    hcomp
  change (∫ ω, f (xn n, ω) ∂(μn n : Measure Ω)) ≤
    ∫ ω, C - g (xn n, ω) + f (xn n, ω) ^ 2 / C ∂(μn n : Measure Ω) at hu
  rw [integral_add (by exact (integrable_const C).sub hg') ((hsq n).div_const C),
      integral_sub (integrable_const C) hg', integral_const, measureReal_univ_eq_one, one_smul,
      integral_div] at hu
  linarith [(div_le_div_of_nonneg_right (hK n) hCp.le).trans_lt htail]

end RenewableSelfRevision.Coefficient

