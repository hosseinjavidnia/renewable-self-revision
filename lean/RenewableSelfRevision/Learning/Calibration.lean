import RenewableSelfRevision.Learning.Clock

open MeasureTheory Set Real Topology Filter
open scoped NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℝ≥0 m}

open TopologicalSpace

theorem drift_right (R : Register μ F) (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun u => R.C u ω) (Ici t) t := by
  have hh : Tendsto (fun u : ℝ≥0 => R.C t ω + R.K * ((u:ℝ) - t)) (𝓝[≥] t)
      (𝓝 (R.C t ω)) := by
    have hc : ContinuousWithinAt (fun u : ℝ≥0 => R.C t ω + R.K * ((u:ℝ) - t))
        (Ici t) t := (continuous_const.add (continuous_const.mul
          (NNReal.continuous_coe.sub continuous_const))).continuousWithinAt
    simpa using hc.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact R.monoC (show t ≤ u from hu) ω
  · filter_upwards [self_mem_nhdsWithin] with u hu
    linarith [R.drift t u hu ω]

theorem logBet_right (R : Register μ F) (z : ℝ) (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun u => logBet R z u ω) (Ici t) t :=
  (continuousWithinAt_const.mul (R.right t ω)).sub
    (continuousWithinAt_const.mul (drift_right R t ω))

variable [IsProbabilityMeasure μ]

theorem all_times (R : Register μ F) (z L : ℝ) :
    μ.real {ω | ∃ t, L < logBet R z t ω} ≤ 1 / exp L := by
  have hh : ∫ ω, bet R z ⊥ ω ∂μ ≤ 1 := by
    change ∫ ω, bet R z 0 ω ∂μ ≤ 1
    simp [bet, logBet, R.M0, R.C0, integral_const, measureReal_univ_eq_one]
  refine le_trans (measureReal_mono ?_) (ville_countable (denseSeq ℝ≥0)
    (register_martingale R z).supermartingale (exp_pos L)
    (fun _ _ => (exp_pos _).le) hh)
  rintro ω ⟨t, ht⟩
  have hc : {u | L < logBet R z u ω} ∈ 𝓝[≥] t :=
    (logBet_right R z t ω).tendsto (lt_mem_nhds ht)
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hc
  obtain ⟨j,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr hv)
  exact ⟨j, exp_le_exp.mpr (le_of_lt (hsub ⟨hj.1.le, hj.2⟩))⟩

/-- Two-sided interval for the compensator, before inverting any physical rates. -/
def interval (s L M : ℝ) :=
  Icc (max 0 ((s*M-L)/(exp s-1))) ((s*M+L)/(1-exp (-s)))

omit [IsProbabilityMeasure μ] in
theorem invert {s : ℝ} (hs : 0 < s) {L M C : ℝ} (hC : 0 ≤ C) :
    C ∈ interval s L M ↔
      s*M - (exp s - 1)*C ≤ L ∧ -s*M - (exp (-s) - 1)*C ≤ L := by
  have h1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have h2 := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  rw [interval, mem_Icc, max_le_iff, and_iff_right hC, div_le_iff₀ h1, le_div_iff₀ h2]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem register_error (R : Register μ F) {s : ℝ} (hs : 0 < s) (L : ℝ) :
    μ.real {ω | ∃ t, R.C t ω ∉ interval s L (R.M t ω)} ≤ 2 / exp L := by
  have he : {ω | ∃ t, R.C t ω ∉ interval s L (R.M t ω)} ⊆
      {ω | ∃ t, L < logBet R s t ω} ∪ {ω | ∃ t, L < logBet R (-s) t ω} := by
    rintro ω ⟨t, ht⟩
    rw [invert hs (nonneg_C R t ω)] at ht
    rcases not_and_or.mp ht with h | h
    · exact Or.inl ⟨t, lt_of_not_ge h⟩
    · exact Or.inr ⟨t, lt_of_not_ge h⟩
  apply (measureReal_mono he).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (all_times R s L) (all_times R (-s) L)).trans
  exact le_of_eq (by ring)



variable {ι Θ : Type*} [Fintype ι]

theorem family_error (R : ι → Register μ F) {s α J : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hJ : 0 < J) (hcard : (Fintype.card ι : ℝ) ≤ J) :
    μ.real {ω | ∃ i t, (R i).C t ω ∉ interval s (log (2*J/α)) ((R i).M t ω)} ≤ α := by
  let L := log (2*J/α)
  let A := fun i => {ω | ∃ t, (R i).C t ω ∉ interval s L ((R i).M t ω)}
  have he : {ω | ∃ i t, (R i).C t ω ∉ interval s (log (2*J/α)) ((R i).M t ω)} =
      ⋃ i, A i := by ext ω; simp [A, L]
  rw [he]
  refine (measureReal_iUnion_fintype_le A).trans ?_
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => register_error (R i) hs L).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, show exp L = 2*J/α from exp_log (by positivity)]
  apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 / (2*J/α))).trans
  exact le_of_eq (by field_simp)

/-- A retained observation may leave several count and exposure histories possible.
Each such history specifies a count and a map from parameters to compensator. -/
def outerRates (box : Set Θ) (compatible : ι → ℝ≥0 → Ω → Set (ℝ × (Θ → ℝ)))
    (s L : ℝ) (t : ℝ≥0) (ω : Ω) : Set Θ :=
  {θ | θ ∈ box ∧ ∀ i, ∃ d ∈ compatible i t ω, d.2 θ ∈ interval s L d.1}

theorem calibrated (R : ι → Register μ F) {s α J : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hJ : 0 < J) (hcard : (Fintype.card ι : ℝ) ≤ J)
    {box : Set Θ} {θ : Θ} (hθ : θ ∈ box)
    {compatible : ι → ℝ≥0 → Ω → Set (ℝ × (Θ → ℝ))}
    (realized : ∀ i t ω, ∃ f, ((R i).M t ω, f) ∈ compatible i t ω ∧ f θ = (R i).C t ω) :
    μ.real {ω | ∃ t, θ ∉ outerRates box compatible s (log (2*J/α)) t ω} ≤ α := by
  refine le_trans (measureReal_mono ?_) (family_error R hs hα hJ hcard)
  rintro ω ⟨t, ht⟩
  by_contra hb
  apply ht
  refine ⟨hθ, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := realized i t ω
  refine ⟨(_, f), hf, ?_⟩
  change f θ ∈ interval s _ ((R i).M t ω)
  rw [he]
  exact Classical.byContradiction fun h => hb ⟨i, t, h⟩

omit [IsProbabilityMeasure μ] in
theorem common_rate_iff {k b A M L s : ℝ} (hA : 0 < A) :
    (k+b)*A ∈ interval s L M ↔
      k+b ∈ Icc (max 0 ((s*M-L)/((exp s-1)*A))) ((s*M+L)/((1-exp (-s))*A)) := by
  rw [interval, mem_Icc, mem_Icc, max_le_iff, max_le_iff,
    ← div_div, ← div_div]
  simp only [div_le_iff₀ hA, le_div_iff₀ hA, mul_nonneg_iff_of_pos_right hA]

omit [IsProbabilityMeasure μ] in
theorem zero_exposure {s L k b : ℝ} (hs : 0 < s) (hl : 0 ≤ L) :
    (k+b)*0 ∈ interval s L 0 := by
  rw [mul_zero, invert hs le_rfl]
  simpa using hl

end RenewableSelfRevision.Learning

