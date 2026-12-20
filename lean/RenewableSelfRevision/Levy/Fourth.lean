/-
Released under the Apache 2.0 license in LICENSE.
-/
import RenewableSelfRevision.Levy.KC
import RenewableSelfRevision.Levy.Path

/-!
For a family of laws on continuous paths over a compact real interval,
a common starting point zero and uniform fourth moment estimates imply
tightness. The real-integral form requires actual integrability.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open ProbabilityTheory MeasureTheory Filter
open scoped ENNReal NNReal Topology

abbrev Window (T : ℝ) := Set.Icc (0:ℝ) T
def start {T : ℝ} (hT : 0 ≤ T) : Window T := ⟨0, le_rfl, hT⟩

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace C(Window T,E)] [BorelSpace C(Window T,E)]
    {S : Set (Measure C(Window T,E))} {C₀ : ℝ}

/-- The exponents are real in the Kolmogorov process API. -/
theorem fourth_process {P : Measure C(Window T,E)} (hc : 0 ≤ C₀)
    (h4 : ∀ s t : Window T, (∫⁻ x, ENNReal.ofReal (‖x s - x t‖^4) ∂P) ≤
      ENNReal.ofReal (C₀ * |(s:ℝ) - (t:ℝ)|^2)) :
    IsKolmogorovProcess (fun t (x : C(Window T,E)) => x t) P 4 2 ⟨C₀,hc⟩ := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro s t
    borelize (E × E)
    exact ((continuous_eval_const s).prodMk (continuous_eval_const t)).measurable
  · intro s t
    have e4 (z : ℝ≥0∞) : z ^ (4:ℝ) = z ^ (4:ℕ) := by
      simp
    have e2 (z : ℝ≥0∞) : z ^ (2:ℝ) = z ^ (2:ℕ) := by
      simp
    have h := h4 s t
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_pow (abs_nonneg _)] at h
    simpa only [e4, e2, edist_dist, dist_eq_norm, Subtype.dist_eq, Real.dist_eq,
      ENNReal.coe_nnreal_eq, NNReal.coe_mk] using h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem tight_fourth_lintegral (hT : 0 ≤ T) (hc : 0 ≤ C₀)
    (h0 : ∀ P ∈ S, ∀ᵐ x ∂P, x (start hT) = 0)
    (h4 : ∀ P ∈ S, ∀ s t : Window T, (∫⁻ x, ENNReal.ofReal (‖x s - x t‖^4) ∂P) ≤
      ENNReal.ofReal (C₀ * |(s:ℝ) - (t:ℝ)|^2)) :
    IsTightMeasureSet S := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c,hc',hcover⟩ := interval_cover T
  exact tight_of_kolmogorov (β := (1:ℝ≥0)/8) (p := 4) (q := 2) (M := ⟨C₀,hc⟩)
    hcover hc' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (start hT) h0 (fun P hP => fourth_process hc (h4 P hP))

theorem tight_fourth (hT : 0 ≤ T) (hc : 0 ≤ C₀)
    (h0 : ∀ P ∈ S, ∀ᵐ x ∂P, x (start hT) = 0)
    (hint : ∀ P ∈ S, ∀ s t : Window T, Integrable (fun x => ‖x s - x t‖^4) P)
    (h4 : ∀ P ∈ S, ∀ s t : Window T, (∫ x, ‖x s - x t‖^4 ∂P) ≤ C₀ * |(s:ℝ) - (t:ℝ)|^2) :
    IsTightMeasureSet S := by
  apply tight_fourth_lintegral hT hc h0
  intro P hP s t
  rw [← ofReal_integral_eq_lintegral_ofReal (hint P hP s t)
    (Eventually.of_forall (fun _ => by positivity))]
  exact ENNReal.ofReal_le_ofReal (h4 P hP s t)

theorem tight_fourth_range {ι : Type*} (μ : ι → ProbabilityMeasure C(Window T,E))
    (hT : 0 ≤ T) (hc : 0 ≤ C₀)
    (h0 : ∀ i, ∀ᵐ x ∂(μ i : Measure C(Window T,E)), x (start hT) = 0)
    (hint : ∀ i, ∀ s t : Window T, Integrable (fun x => ‖x t - x s‖^4) (μ i : Measure C(Window T,E)))
    (h4 : ∀ i, ∀ s t : Window T, (∫ x, ‖x t - x s‖^4 ∂(μ i : Measure C(Window T,E))) ≤
      C₀ * dist t s ^2) :
    IsTightMeasureSet (Set.range (fun i => (μ i : Measure C(Window T,E)))) := by
  refine tight_fourth hT hc ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact h0 i
  · rintro _ ⟨i,rfl⟩
    exact fun s t => hint i t s
  · rintro _ ⟨i,rfl⟩
    exact fun s t => h4 i t s

end RenewableSelfRevision.Levy
