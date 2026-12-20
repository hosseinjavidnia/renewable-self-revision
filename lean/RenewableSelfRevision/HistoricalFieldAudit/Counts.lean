import RenewableSelfRevision.Response.Confidence
import RenewableSelfRevision.HistoricalFieldAudit.Ergodic

/-! No independent-increment hypothesis is required for the asymptotic transfer.
Poisson marginals at the squares and monotonicity of the count already suffice. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology
open Predictor HistoricalDynamics.Fields

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

theorem poisson_variance {t : ℝ} (ht : 0 ≤ t) (N : A → ℕ) (hm : Measurable N)
    (h : ∀ i, μ.real {x | N x=i} = poisson t i) :
    Integrable (fun x => ((N x:ℝ)-t)^2) μ ∧ (∫ x, ((N x:ℝ)-t)^2 ∂μ) = t := by
  let f (i : ℕ) := ((i:ℝ)-t)^2
  have he (i) : μ.map N {i} = ENNReal.ofReal (poisson t i) := by
    rw [← h,Measure.map_apply hm (measurableSet_singleton i),measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hL : (∫⁻ i, ENNReal.ofReal (f i) ∂μ.map N) = ENNReal.ofReal t := by
    have hu := ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (poisson_nn ht i)
      (sq_nonneg ((i:ℝ)-t))) (Response.variance t).summable
    rw [(Response.variance t).tsum_eq] at hu
    rw [lintegral_countable',hu]
    exact tsum_congr fun i => by rw [he,ENNReal.ofReal_mul (poisson_nn ht i),mul_comm]
  have hp : (0 : ℕ → ℝ) ≤ᵐ[μ.map N] f := Eventually.of_forall fun _ => sq_nonneg _
  have hf := (measurable_of_countable f).aestronglyMeasurable (μ:=μ.map N)
  have hi : Integrable f (μ.map N) := ⟨hf,(hasFiniteIntegral_iff_ofReal hp).mpr
    (by rw [hL]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨(integrable_map_measure hf hm.aemeasurable).mp hi,?_⟩
  change (∫ x, f (N x) ∂μ) = _
  rw [← integral_map hm.aemeasurable hf,integral_eq_lintegral_of_nonneg_ae hp hf,
    hL,ENNReal.toReal_ofReal ht]

theorem counts (N : A → ℝ → ℕ) (hu : ∀ᵐ x ∂μ, Monotone (N x))
    (hm : ∀ n : ℕ, Measurable (fun x => N x ((n:ℝ)^2)))
    (h : ∀ n i : ℕ, μ.real {x | N x ((n:ℝ)^2)=i} = poisson ((n:ℝ)^2) i) :
    ∀ᵐ x ∂μ, Tendsto (fun t => (N x t:ℝ) / t) atTop (𝓝 1) := by
  let M (x : A) (t : ℝ) := (N x t:ℝ)
  have hM : ∀ᵐ x ∂μ, Monotone (M x) :=
    hu.mono fun _ hx _ _ hst => Nat.cast_le.mpr (hx hst)
  have he (n : ℕ) (hn : 0 < n) :
      deviation M 1 n = fun x => (M x ((n:ℝ)^2) - (n:ℝ)^2)^2 / ((n:ℝ)^2)^2 := by
    ext x
    unfold deviation
    field_simp
  have hp (n : ℕ) := poisson_variance (sq_nonneg (n:ℝ)) _ (hm n) (h n)
  apply average M hM (C:=1)
  · intro n
    by_cases hn : 0 < n
    · rw [he n hn]
      exact (hp n).1.div_const _
    rw [Nat.eq_zero_of_not_pos hn]
    have h₀ : deviation M 1 0 = fun _ => 1 := by ext; simp [deviation]
    rw [h₀]; exact integrable_const 1
  · intro n hn
    rw [he n hn,integral_div]
    change (∫ x, ((N x ((n:ℝ)^2):ℝ) - (n:ℝ)^2)^2 ∂μ) / _ ≤ _
    rw [(hp n).2]
    field_simp
    exact le_rfl

theorem paid_rate {a : A → ℝ → ℝ} {g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun t => a x t / t) atTop (𝓝 g))
    (N : A → ℝ → ℕ) (hu : ∀ᵐ x ∂μ, Monotone (N x))
    (hm : ∀ n : ℕ, Measurable (fun x => N x ((n:ℝ)^2)))
    (h : ∀ n i : ℕ, μ.real {x | N x ((n:ℝ)^2)=i} = poisson ((n:ℝ)^2) i) :
    ∀ᵐ x ∂μ, ∀ τ : ℝ, ∀ E : ℝ → ℝ,
      (∀ t ≥ τ, |E t - (N x (r*(a x t-a x τ)):ℝ)/3| ≤ 2) →
      Tendsto (fun t => E t/t) atTop (𝓝 (r*g/3)) := by
  filter_upwards [counts N hu hm h,hu,ha] with x hN hmono hx
  intro τ E he
  exact clock hg hx hr τ (N:=fun t => (N x t:ℝ))
    (fun _ _ hst => Nat.cast_le.mpr (hmono hst)) (hN.comp tendsto_natCast_atTop_atTop) E he

end RenewableSelfRevision.HistoricalFieldAudit
