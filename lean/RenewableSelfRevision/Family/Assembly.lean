import RenewableSelfRevision.Family.Mark
noncomputable section
namespace RenewableSelfRevision.Family
open Predictor MeasureTheory Filter Set Finset
open scoped Matrix.Norms.Operator Classical
variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype J] {μ : Measure Ω}
  {N : Ω → ℕ} {S : ℕ → Set Ω} {Q : Matrix A A ℝ}
  {a L : ℝ} {i : A} {w : A → J → ℝ} {f : ℝ → A → J → ℝ}

/-- Law at a clock tick conditional on time and pre-tick state. M is
the probability of being alive in each state after n clock ticks. -/
structure Ticks (μ : Measure Ω) (N : Ω → ℕ) (Q : Matrix A A ℝ)
    (a L : ℝ) (i : A) (w : A → J → ℝ) (f : ℝ → A → J → ℝ) where
  positive : 0 < a
  matrix : Subkernel (Step Q a)
  M : ℕ → A → ℝ
  start : ∀ j, M 0 j = if i=j then 1 else 0
  advance : ∀ n j, M (n+1) j = ∑ k, M n k * Step Q a k j
  nn : ∀ j k, 0 ≤ w j k
  total : ∀ j, ∑ k, w j k ≤ 1
  measurable : ∀ j k, Measurable (fun t => f t j k)
  chance : ∀ t ∈ Ioc 0 L, ∀ j k, f t j k ∈ Icc (0:ℝ) 1
  obs : Measurable N
  E : ℕ → A → Set Ω
  seen : ∀ n j, MeasurableSet (E n j)
  one : ∀ n, Pairwise (Function.onFun Disjoint (E n))
  count : ∀ᵐ z ∂μ, HasSum (fun n => (⋃ j, E n j).indicator (1 : Ω → ℝ) z) (N z:ℝ)
  mark : ∀ n j, μ.real (E n j) = ∫ t in Ioc (0:ℝ) L,
    deriv (fun v => 1-Response.cdf (n+1) (a*v)) t * M n j * ∑ k, w j k*f t j k

def Ticks.records (H : Ticks μ N Q a L i w f) :
    Records μ N Q a L i (fun j => debit a (w j)) (fun t j => qualified (w j) (f t j)) where
  positive := H.positive
  capacity := fun j => ⟨mul_nonneg H.positive.le (sum_nonneg fun k _ => H.nn j k),
    mul_le_of_le_one_right H.positive.le (H.total j)⟩
  matrix := H.matrix
  measurable := fun j => by
    unfold qualified
    exact (Finset.measurable_fun_sum _ fun k _ =>
      measurable_const.mul (H.measurable j k)).div_const _
  chance := fun t ht j => (weighted _ _ (H.nn j) (H.chance _ ht j)).1
  obs := H.obs
  E := H.E
  seen := H.seen
  one := H.one
  count := H.count
  mark := by
    intro n j
    rw [H.mark]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    rw [mapped i H.M H.start H.advance]
    exact density H.positive n _ _ (H.nn j) (H.chance t ht j) _ _

end RenewableSelfRevision.Family
