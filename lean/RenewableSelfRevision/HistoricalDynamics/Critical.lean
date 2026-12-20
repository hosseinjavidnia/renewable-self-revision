import RenewableSelfRevision.HistoricalDynamics.Shared
import Mathlib.Probability.IdentDistrib

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Shared
open Set Filter Topology MeasureTheory ProbabilityTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem truncate (X Y : Ω → ℝ) (same : IdentDistrib X Y μ μ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hd : Integrable (fun ω => Y ω - X ω) μ) :
    (∫ ω, Y ω - X ω ∂μ) = 0 := by
  let f (n : ℕ) (u : ℝ) := min u n
  have ht (n : ℕ) : IdentDistrib (f n ∘ X) (f n ∘ Y) μ μ :=
    same.comp (by unfold f; fun_prop)
  have hi {Z : Ω → ℝ} (n : ℕ) (hm : AEMeasurable Z μ) (hz : ∀ᵐ ω ∂μ, 0 ≤ Z ω) :
      Integrable (f n ∘ Z) μ := by
    refine (integrable_const (n:ℝ)).mono'
      ((show Measurable (f n) by unfold f; fun_prop).comp_aemeasurable hm).aestronglyMeasurable ?_
    filter_upwards [hz] with ω ho
    simp only [Function.comp_apply,f,Real.norm_eq_abs,abs_of_nonneg (le_min ho (Nat.cast_nonneg _))]
    exact min_le_right _ _
  let D (n : ℕ) := (f n ∘ Y) - (f n ∘ X)
  have hi' (n : ℕ) : Integrable (D n) μ :=
    (hi n same.aemeasurable_snd hy).sub (hi n same.aemeasurable_fst hx)
  have he (n : ℕ) : (∫ ω, D n ω ∂μ) = 0 := by
    rw [show (fun ω => D n ω) = (fun ω => (f n ∘ Y) ω - (f n ∘ X) ω) from rfl,
      integral_sub (hi n same.aemeasurable_snd hy) (hi n same.aemeasurable_fst hx)]
    exact sub_eq_zero.mpr (ht n).integral_eq.symm
  have hh : Tendsto (fun n => ∫ ω, D n ω ∂μ) atTop (𝓝 (∫ ω, Y ω - X ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖Y ω - X ω‖)
      (fun n => (hi' n).aestronglyMeasurable) hd.norm
    · intro n
      refine Eventually.of_forall (fun ω => ?_)
      simp only [D,Pi.sub_apply,Function.comp_apply,f,Real.norm_eq_abs]
      rw [abs_le]
      have h := le_abs_self (Y ω-X ω)
      have h' := neg_le_abs (Y ω-X ω)
      rcases le_total (X ω) (n:ℝ) with h1|h1 <;> rcases le_total (Y ω) (n:ℝ) with h2|h2
      · rw [min_eq_left h1,min_eq_left h2]; constructor <;> linarith
      · rw [min_eq_left h1,min_eq_right h2]; constructor <;> linarith
      · rw [min_eq_right h1,min_eq_left h2]; constructor <;> linarith
      · rw [min_eq_right h1,min_eq_right h2]; constructor <;> linarith
    · refine Eventually.of_forall (fun ω => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (X ω)),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y ω))] with i h h'
      simp [D,f,min_eq_left h,min_eq_left h']
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun n => (he n).symm))

theorem sharedNecessary (X Y m : Ω → ℝ) (same : IdentDistrib X Y μ μ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hd : Integrable (fun ω => Y ω - X ω) μ)
    (hm : ∀ᵐ ω ∂μ, 0 < m ω) (hi : Integrable (fun ω => log (m ω)) μ)
    (h : ∀ᵐ ω ∂μ, exp (X ω) = 1 + exp (Y ω) / m ω) :
    0 < ∫ ω, log (m ω) ∂μ := by
  let W := fun ω => log (m ω) - (Y ω - X ω)
  have hp : ∀ᵐ ω ∂μ, 0 < W ω := by
    filter_upwards [h,hm] with ω he h'
    have hh := log_lt_log (div_pos (exp_pos (Y ω)) h')
      (show exp (Y ω) / m ω < exp (X ω) by rw [he]; linarith)
    rw [log_div (exp_pos _).ne' h'.ne',log_exp,log_exp] at hh
    unfold W
    linarith
  have hh : 0 < ∫ ω, W ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h' => h'.le) (hi.sub hd)]
    have hs : Function.support W =ᵐ[μ] Set.univ := by
      filter_upwards [hp] with ω hw
      exact propext (iff_of_true hw.ne' (Set.mem_univ ω))
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  unfold W at hh
  rwa [integral_sub hi hd,truncate X Y same hx hy hd,sub_zero] at hh

end RenewableSelfRevision.HistoricalDynamics.Shared
