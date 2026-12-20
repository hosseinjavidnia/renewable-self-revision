import RenewableSelfRevision.HistoricalDynamics.Exhaustion
import RenewableSelfRevision.HistoricalDynamics.Entrance

noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {τ : Ω → ℝ≥0∞}
  {W G : ℕ → Ω → ℝ} {w c : ℝ}

def stop (τ : Ω → ℝ≥0∞) (n : ℕ) (u : Ω) := min (n:ℝ≥0∞) (τ u)

omit [MeasurableSpace Ω] in
theorem finite_time (n : ℕ) (u : Ω) : stop τ n u ≠ ⊤ :=
  (min_le_left _ _).trans_lt (ENNReal.natCast_lt_top _) |>.ne

theorem estimate (hm : Measurable τ) (hc : 0 < c)
    (hi : ∀ n, Integrable (G n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] W n)
    (he : ∀ n, (∫ u, W n u ∂μ) = w + ∫ u, G n u ∂μ)
    (hd : ∀ n, ∀ᵐ u ∂μ, G n u ≤ -c*(stop τ n u).toReal) (n : ℕ) :
    (∫⁻ u, stop τ n u ∂μ) ≤ ENNReal.ofReal (w/c) := by
  let f := fun u => (stop τ n u).toReal
  have hh : Integrable f μ := by
    refine (integrable_const (n:ℝ)).mono'
      (measurable_const.min hm |>.ennreal_toReal |>.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
      (min_le_left (n:ℝ≥0∞) (τ u))
  have hr := integral_mono_ae (hi n) (hh.const_mul (-c)) (hd n)
  rw [integral_const_mul] at hr
  have hs := integral_nonneg_of_ae (hn n)
  rw [he n] at hs
  have hu : (∫ u, f u ∂μ) ≤ w/c := (le_div_iff₀ hc).mpr (by linarith)
  have he' := ofReal_integral_eq_lintegral_ofReal hh
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  simp only [f,ENNReal.ofReal_toReal (finite_time _ _)] at he'
  rw [←he']
  exact ENNReal.ofReal_le_ofReal hu

theorem stopped (hm : Measurable τ) (hc : 0 < c)
    (hi : ∀ n, Integrable (G n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] W n)
    (he : ∀ n, (∫ u, W n u ∂μ) = w + ∫ u, G n u ∂μ)
    (hd : ∀ n, ∀ᵐ u ∂μ, G n u ≤ -c*(stop τ n u).toReal) :
    (∫⁻ u, τ u ∂μ) ≤ ENNReal.ofReal (w/c) := by
  have hu (u : Ω) : τ u = ⨆ n, stop τ n u := by
    change τ u = ⨆ n : ℕ, (n:ℝ≥0∞) ⊓ τ u
    rw [←iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]
  conv_lhs => arg 2; ext u;rw [hu u]
  rw [lintegral_iSup (f:=stop τ) (fun _ => measurable_const.min hm)
    (fun m n h u => min_le_min (by exact_mod_cast h) le_rfl)]
  exact iSup_le (estimate hm hc hi hn he hd)

omit [IsProbabilityMeasure μ] in
theorem conditional {A : Set Ω} (ha : 0 < μ.real A) (hc : 0 < c) (hw : 0 ≤ w)
    (ht : (∫⁻ u, τ u ∂μ) ≤ ENNReal.ofReal (w/c)) :
    (∫⁻ u in A, τ u ∂μ).toReal / μ.real A ≤ w/(c*μ.real A) := by
  rw [←div_div]
  exact div_le_div_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono_set (subset_univ A)).trans (by rw [Measure.restrict_univ];exact ht))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))) ha.le
end RenewableSelfRevision.ReturnTime
