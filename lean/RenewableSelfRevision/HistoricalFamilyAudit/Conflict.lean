import RenewableSelfRevision.HistoricalFamilyAudit.Cycle

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Cycle
open ProbabilityTheory MeasureTheory Filter Set Finset Topology Real
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}

def tests : Option (Fin n) → Set ℕ
  | none => {0}
  | some _ => {0}ᶜ

def rate (r : ℝ) (d : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => n*r
  | some i => d i

def gap (r : ℝ) (d : Fin n → ℝ) := exp (-(n*r))*∏ i, (1-exp (-d i))

theorem positive (r : ℝ) {d : Fin n → ℝ} (hd : ∀ i,0 < d i) : 0 < gap r d :=
  mul_pos (exp_pos _) (Finset.prod_pos fun i _ =>
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hd i))))

/-- The extra sample is extended to histories with no first installation.
It has the fresh joint law of the future proposals. Index none aggregates
the three prohibited clocks. The others cover one time unit each. -/
theorem mass (r : ℝ) (d : Fin n → ℝ) (Y : Option (Fin n) → Ω → ℕ)
    (hy : ∀ i,Measurable (Y i)) (hi : iIndepFun Y μ)
    (hl : ∀ i k,(μ.map (Y i)).real {k} = Predictor.poisson (rate r d i) k) :
    μ.real (⋂ i,Y i ⁻¹' tests i) = gap r d := by
  have hm := hi.meas_iInter (s:=fun i => Y i ⁻¹' tests i)
    (fun i => ⟨tests i,(Set.to_countable _).measurableSet,rfl⟩)
  have he (i) : μ.real (Y i ⁻¹' {0}) = exp (-(rate r d i)) := by
    rw [←map_measureReal_apply (hy i) (measurableSet_singleton _),hl]
    simp [Predictor.poisson]
  have hf (i : Fin n) : μ.real (Y (some i) ⁻¹' tests (some i)) = 1-exp (-d i) := by
    rw [tests,Set.preimage_compl,measureReal_compl ((hy _) (measurableSet_singleton _)),
      he,measureReal_univ_eq_one,rate]
  rw [measureReal_def,hm,ENNReal.toReal_prod,Fintype.prod_option]
  change μ.real (Y none ⁻¹' {0}) * ∏ i,μ.real (Y (some i) ⁻¹' tests (some i)) = _
  rw [he,rate]
  simp_rw [hf]
  rfl

/-- Symmetric histories identify a mismatched start. Under no resets, a
qualification on this copy would require an occupied site at interval n.
If no first label occurs, both copies fail. -/
theorem obstruction (r : ℝ) (d : Fin n → ℝ) (Y : Option (Fin n) → Ω → ℕ)
    (hy : ∀ i,Measurable (Y i)) (hi : iIndepFun Y μ)
    (hl : ∀ i k,(μ.map (Y i)).real {k} = Predictor.poisson (rate r d i) k)
    (A : Bool → Set Ω) (hA : ∀ b,MeasurableSet (A b))
    (p : Bool → Ω → Run n)
    (first : ∀ᵐ ω ∂μ, (∀ b,ω ∉ A b) ∨ ∃ b,
      (Y none ω = 0 → ω ∈ A b → ∃ j < n,(p b ω).on n 0 j) ∧
      (∀ j : Fin n, Y (some j) ω ≠ 0 → ∃ k < (p b ω).length j,
        ¬(p b ω).on j (k+1) j)) :
    min (μ.real (A true)) (μ.real (A false)) ≤ 1 - gap r d/2 := by
  have h : (⋂ i,Y i ⁻¹' tests i) ≤ᵐ[μ] (((A true)ᶜ ∪ (A false)ᶜ) : Set Ω) := by
    filter_upwards [first] with ω hfirst hω
    have hc := Set.mem_iInter.mp hω
    rcases hfirst with h | ⟨b,hb,hp⟩
    · exact Or.inl (h true)
    have hbad : ω ∉ A b := by
      intro hw
      obtain ⟨j,hj,hon⟩ := hb (hc none) hw
      exact (p b ω).emptied (fun t ht => hp ⟨t,ht⟩ (hc (some ⟨t,ht⟩))) j hj hon
    cases b
    · exact Or.inr hbad
    exact Or.inl hbad
  have he := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)).trans (measureReal_union_le _ _)
  change μ.real (⋂ i,Y i ⁻¹' tests i) ≤ _ at he
  rw [mass r d Y hy hi hl,measureReal_compl (hA _),measureReal_compl (hA _),
    measureReal_univ_eq_one] at he
  linarith [min_le_left (μ.real (A true)) (μ.real (A false)),
    min_le_right (μ.real (A true)) (μ.real (A false))]

theorem prevents_limit {r : ℝ} {d : Fin n → ℝ} (hd : ∀ i,0 < d i)
    {s : ℕ → ℝ} (hs : ∀ i,s i ≤ 1-gap r d/2) : ¬Tendsto s atTop (𝓝 1) := by
  intro h
  have he := le_of_tendsto h (Eventually.of_forall hs)
  linarith [positive r hd]

theorem competing_labels {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (a/(a+b)) (b/(a+b)) ≤ 1/2 := by
  have he : a/(a+b)+b/(a+b)=1 := by rw [←add_div,div_self (by positivity)]
  linarith [min_le_left (a/(a+b)) (b/(a+b)),min_le_right (a/(a+b)) (b/(a+b))]

end RenewableSelfRevision.HistoricalFamilyAudit.Cycle
