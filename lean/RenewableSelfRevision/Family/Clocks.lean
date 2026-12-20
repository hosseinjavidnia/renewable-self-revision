import RenewableSelfRevision.Family.Counts
noncomputable section
namespace RenewableSelfRevision.Family
open Predictor MeasureTheory Filter Set Finset
open scoped Matrix.Norms.Operator Classical
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : Ω → ℕ} {S : ℕ → Set Ω} {Q : Matrix A A ℝ}
  {a L : ℝ} {i : A} {b : A → ℝ} {σ : ℝ → A → ℝ}

/-- n prior steps followed by an arrival, an actual paid emission at
that step from j, and later qualification. The law for each tick is
needed only at this one-parent marginal level. -/
structure Records (μ : Measure Ω) (N : Ω → ℕ) (Q : Matrix A A ℝ)
    (a L : ℝ) (i : A) (b : A → ℝ) (σ : ℝ → A → ℝ) where
  positive : 0 < a
  capacity : ∀ j, b j ∈ Icc 0 a
  matrix : Subkernel (Step Q a)
  measurable : ∀ j, Measurable (fun t => σ t j)
  chance : ∀ t ∈ Ioc 0 L, ∀ j, σ t j ∈ Icc (0:ℝ) 1
  obs : Measurable N
  E : ℕ → A → Set Ω
  seen : ∀ n j, MeasurableSet (E n j)
  one : ∀ n, Pairwise (Function.onFun Disjoint (E n))
  count : ∀ᵐ w ∂μ, HasSum (fun n => (⋃ j, E n j).indicator (1 : Ω → ℝ) w) (N w:ℝ)
  mark : ∀ n j, μ.real (E n j) = ∫ t in Ioc (0:ℝ) L,
    a*poisson (a*t) n*(Step Q a^n) i j*(b j/a)*σ t j

namespace Records
variable (R : Records μ N Q a L i b σ)
include R

theorem tick (n : ℕ) :
    μ.real (⋃ j, R.E n j) =
    ∫ t in Ioc (0:ℝ) L, poisson (a*t) n*rate i (Step Q a^n) b σ t := by
  rw [measureReal_iUnion_fintype (R.one n) (R.seen n)]
  unfold rate
  simp_rw [mul_sum]
  have ha := R.positive
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro j _
    rw [R.mark]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    field_simp
  intro j _
  let f := fun t => poisson (a*t) n * (Step Q a^n) i j * b j
  have hh : Continuous f := by unfold f poisson;fun_prop
  have hi : IntegrableOn f (Ioc 0 L) volume := hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine hi.norm.mono' (by exact (Measurable.mul (by unfold poisson;fun_prop)
    (measurable_const.mul (measurable_const.mul (R.measurable j)))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,Real.norm_eq_abs,abs_mul,←mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [abs_of_nonneg (R.chance t ht j).1];exact (R.chance t ht j).2)

theorem measured :
    Integrable (fun z => (N z:ℝ)) μ ∧ mean μ N = reward i Q b σ L := by
  apply tick_total R.obs (fun n => MeasurableSet.iUnion (R.seen n)) R.count
  exact (reward_sum i R.positive R.matrix R.capacity R.measurable R.chance).congr_fun
    fun n => R.tick n

theorem establish (h : ¬∀ᵐ z ∂μ, N z = 1)
    (here : S 0 = univ) (seen : ∀ n, MeasurableSet (S n)) (decreasing : Antitone S)
    (split : ∀ n k, μ.real ({w | N w = k} ∩ (S (n+1))ᶜ) =
      μ.real {w | N w = k} * ∏ _i : Fin k, μ.real (S n)ᶜ) :
    0 < μ.real (⋂ n, S n) ↔ 1 < reward i Q b σ L := by
  obtain ⟨hi,hh⟩ := R.measured
  rw [←hh]
  exact (show Law μ N S from ⟨R.obs,hi,here,seen,decreasing,split⟩).lives h

end Records
end RenewableSelfRevision.Family
