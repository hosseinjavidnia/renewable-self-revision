import RenewableSelfRevision.Probe.Experiment

noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Markov Markov.Law Reserve
open scoped Classical
variable {ι S A E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K b : ℝ} {w : List A} {x : ι → ℝ} {i : S}
  {F : Set C(Wiener.Time T,E)}

def sample (T B : ℝ) (i : S) (F : Set C(Wiener.Time T,E)) :=
  Q.probability (horizon T B) i (fun v => Q.scaledPath Y i T B v ∈ F)

omit [Fintype S] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sample_eq (B : ℝ) (i : S) (hf : MeasurableSet F) :
    sample Q Y T B i F = (Q.sequenceLaw (T:=T) Y i B : Measure C(Wiener.Time T,E)).real F := by
  have he : (Q.sequenceLaw (T:=T) Y i B : Measure C(Wiener.Time T,E)).real F =
      ∫ _ in F, (1:ℝ) ∂(Q.sequenceLaw (T:=T) Y i B : Measure C(Wiener.Time T,E)) := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [he,← integral_indicator hf,sequenceLaw,distribution_integral]
  symm
  exact Q.expect_congr fun v _ _ => by simp only [Set.indicator]

theorem sample_upper (hy : Q.center o (Q.row Y) = 0) (ht : 0 < T)
    (hf : IsClosed F) (h : (window (Q.driver o (Q.correct o Y)) T).real F < b) :
    ∀ᶠ B in atTop, ∀ i, sample Q (Q.correct o Y) T B i F < b := by
  rw [eventually_all]
  intro i
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (Q.row_invariance o i _ (Q.correct_centered o hy) ht.le) hf
  have hh := hp.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr h)
  filter_upwards [eventually_lt_of_limsup_lt hh] with B he
  rw [sample_eq Q _ B i hf.measurableSet]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp he

theorem sample_lower (hy : Q.center o (Q.row Y) = 0) (ht : 0 < T)
    (hf : IsOpen F) (h : b < (window (Q.driver o (Q.correct o Y)) T).real F) :
    ∀ᶠ B in atTop, ∀ i, b < sample Q (Q.correct o Y) T B i F := by
  rw [eventually_all]
  intro i
  rcases le_or_gt 0 b with hb|hb
  · have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (Q.row_invariance o i _ (Q.correct_centered o hy) ht.le) hf
    have hh := lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).mpr h) hp
    filter_upwards [eventually_lt_of_lt_liminf hh] with B he
    rw [sample_eq Q _ B i hf.measurableSet]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).mp he
  exact Eventually.of_forall fun B => by rw [sample_eq Q _ B i hf.measurableSet]; exact hb.trans_le measureReal_nonneg

end RenewableSelfRevision.Probe
