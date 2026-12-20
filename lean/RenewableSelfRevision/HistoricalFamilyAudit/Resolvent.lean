import RenewableSelfRevision.HistoricalTransitionAudit.Transient
import RenewableSelfRevision.Family.Assembly

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics HistoricalTransitionAudit Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S] [Nonempty S] {G : Matrix S S ℝ} {T : ℝ}

theorem occupancy (hT : 0 < T) (ht : ‖flow G T‖ < 1)
    (v : S → ℝ) (i : S) :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..(n*T), (flow G t *ᵥ v) i) atTop
      (𝓝 (((-G)⁻¹ *ᵥ v) i)) := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  have he (n : ℕ) : (∫ t in (0:ℝ)..(n*T), (flow G t *ᵥ v) i) =
      Flux.row v i (dwell G (n*T)) := by
    rw [dwell,←(Flux.row v i).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    rfl
  simp_rw [he]
  exact ((Flux.row v i).continuous.tendsto _).comp (phaseLimits G hT ht).1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Successful absorption by finite times, exhausted along nT. -/
theorem hit (hT : 0 < T) (ht : ‖flow G T‖ < 1)
    (v : S → ℝ) (i : S) (E : ℕ → Set Ω) (mono : Monotone E)
    (law : ∀ n : ℕ, μ.real (E n) =
      flow (Flux.extended G (fun j (_ : Unit) => v j)) (n*T) (.inl i) (.inr ())) :
    μ.real (⋃ n,E n) = ((-G)⁻¹ *ᵥ v) i := by
  have hf : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n,E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop mono)
  apply tendsto_nhds_unique hf
  simp_rw [law, Flux.deadline]
  exact occupancy hT ht v i

variable {J : Type*} [Fintype J] {a : ℝ} {i : S} {w p : S → J → ℝ}

/-- Ticks marked by eventual success, truncated only at the parent's launch time.
No independence between the marks of the same parent is used. -/
theorem launches (hT : 0 < T) (ht : ‖flow G T‖ < 1)
    (N : ℕ → Ω → ℕ) (mono : Monotone N)
    (H : ∀ n : ℕ, Family.Ticks μ (N n) G a (n*T) i w (fun _ => p)) :
    let V := fun j => Family.debit a (w j) * Family.qualified (w j) (p j)
    let L := fun ω => ⨆ n, (N n ω : ℝ≥0∞)
    0 ≤ ((-G)⁻¹ *ᵥ V) i ∧ (∫⁻ ω,L ω ∂μ) = ENNReal.ofReal (((-G)⁻¹ *ᵥ V) i) ∧
    ∀ᵐ ω ∂μ, L ω < ⊤ := by
  intro V L
  have he (n : ℕ) : Family.mean μ (N n) =
      ∫ t in (0:ℝ)..(n*T), (flow G t *ᵥ V) i := by
    rw [((H n).records.measured).2, intervalIntegral.integral_of_le (by positivity)]
    rfl
  have hl : Tendsto (fun n => Family.mean μ (N n)) atTop (𝓝 (((-G)⁻¹ *ᵥ V) i)) := by
    simp_rw [he]
    exact occupancy hT ht V i
  have hm : Monotone (fun n ω => (N n ω : ℝ≥0∞)) :=
    fun m n h ω => Nat.cast_le.mpr (mono h ω)
  have hs : ∀ n, Measurable (fun ω => (N n ω : ℝ≥0∞)) := fun n => (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (H n).obs
  have hr : (∫⁻ ω,L ω ∂μ) = ENNReal.ofReal (((-G)⁻¹ *ᵥ V) i) := by
    unfold L
    rw [lintegral_iSup hs hm]
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => lintegral_mono (hm h)))
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).congr'
    filter_upwards with n
    change ENNReal.ofReal (∫ ω, (N n ω : ℝ) ∂μ) = _
    rw [ofReal_integral_eq_lintegral_ofReal ((H n).records.measured).1
      (Eventually.of_forall fun _ => by positivity)]
    simp
  refine ⟨ge_of_tendsto hl (Eventually.of_forall fun n => ?_),hr,?_⟩
  · exact integral_nonneg (fun _ => Nat.cast_nonneg _)
  · apply ae_lt_top (Measurable.iSup hs)
    rw [hr]
    exact ENNReal.ofReal_ne_top

end RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
