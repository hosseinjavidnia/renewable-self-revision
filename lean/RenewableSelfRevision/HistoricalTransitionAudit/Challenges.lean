import RenewableSelfRevision.HistoricalTransitionAudit.Cycles
import RenewableSelfRevision.HistoricalDynamics.Selection

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Challenges
open Real MeasureTheory HistoricalDynamics Cycles Set Filter Topology
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]

theorem conditional (ν : ℕ → Measure Ω) [∀ n,IsFiniteMeasure (ν n)] (guess : ℕ → Ω → S → ℝ)
    (normalized : ∀ i w,∑ x,guess i w x=1)
    (law : ∀ i, (ν (i+1)).real univ ≤
      ∫ w, (∑ x, guess i w x) / Fintype.card S ∂ν i)
    (n : ℕ) :
    (ν n).real univ ≤ (ν 0).real univ * ((Fintype.card S:ℝ)⁻¹)^n := by
  apply iterated (p:=fun n => (ν n).real univ) (by positivity)
  intro i
  exact (law i).trans (by simp [normalized,smul_eq_mul])

theorem binary (r : ℕ) (h : r≤3) :
    0<10-r ∧ min 10 (10-r+4*2)=10 ∧ min 6 (1+4)-4=1 := by omega

theorem ternary (r : ℕ) (h : r≤6) :
    0<12-r ∧ min 12 (12-r+4*2)=12 ∧ min 6 (1+4)-4=1 := by omega

theorem exampleRate :
    (1/10:ℝ)/((1/10)+(1-(1/10))*(1/3)^8)=729/730 ∧
    (2^(2*5):ℕ)=1024 ∧ (3^(2*3):ℕ)=729 ∧ (4^(2*2):ℕ)=256 := by norm_num

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem hazard (U : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (U i))
    (hf : ∀ n, μ.real (pending U 0 (n+1))=μ.real (pending U 0 n)*(99/100)) :
    μ.real (pending U 0 10)=(99/100)^10 ∧
    μ {ω | ∀ i,ω∉U i}=0 ∧
    (∫⁻ ω,cost U 1 ω ∂μ)=100 := by
  have he (n : ℕ) : μ.real (pending U 0 n)=(99/100)^n := by
    induction n with
    | zero => simp [pending]
    | succ n ih => rw [hf,ih,pow_succ]
  refine ⟨he _,?_,?_⟩
  · have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤99/100) (by norm_num)
    have h : μ.real {ω | ∀ i,ω∉U i} ≤ 0 := by
      apply ge_of_tendsto' hh
      intro n
      rw [←he]
      exact measureReal_mono (fun _ hw _ _ => hw _)
    exact (ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm h measureReal_nonneg) |>.resolve_right (measure_ne_top μ _)
  · unfold cost
    rw [lintegral_tsum (f:=fun i => (pending U 0 i).indicator (fun _ => ENNReal.ofReal 1))
      (fun i => (measurable_const.indicator (Cycles.seen U hm 0 i)).aemeasurable)]
    have hh (i : ℕ) : μ (pending U 0 i)=ENNReal.ofReal ((99/100:ℝ)^i) := by
      rw [←he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    simp_rw [lintegral_indicator (Cycles.seen U hm 0 _),setLIntegral_const,hh,ENNReal.ofReal_one,one_mul]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

end RenewableSelfRevision.HistoricalTransitionAudit.Challenges
