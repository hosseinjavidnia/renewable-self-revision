import RenewableSelfRevision.Counting.Scores

/-! Population and cost of starting from deposition. Weigh complete
laws before restricting to entrants. Preparation charges apply even
where the site never enters operation. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {k : Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}
open Matrix Renewal
variable [Fintype S] [MeasurableSingletonClass S] {M : Matrix S S ℝ} {u : S → ℝ}
variable {I : Type*} (π : I → ℝ≥0∞) (ν : I → Measure Ω) (E : Set Ω)
  (J : I → Kernel S S) (P : I → Matrix S S ℝ) (v : I → S → ℝ)

def starts := Measure.sum fun i => π i • ν i

theorem survive (hE : MeasurableSet E) (hn : ∀ n, MeasurableSet (alive n))
    (h : ∀ i, Observed ((ν i).restrict E) X alive (J i) (P i) (v i)) (n : ℕ) :
    starts π ν (alive n ∩ E) =
      ∑' i, π i * ENNReal.ofReal (v i ⬝ᵥ ((P i)^n *ᵥ 1)) := by
  rw [starts,Measure.sum_apply _ ((hn n).inter hE)]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply,smul_eq_mul,← Measure.restrict_apply (hn n),(h i).finite,
    ← finish_mass,← full_mass]
  rfl

variable (charge : ℕ → Ω → ℝ≥0∞) (c : S → ℝ)

def total (alive : ℕ → Set Ω) (prep : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :=
  prep ω + E.indicator (fun w => ∑ j ∈ Finset.range n,
    (alive j).indicator (charge j) w) ω

theorem cumulative (h : Observed μ X alive k M u)
    (hc : 0 ≤ c) (hb : ∀ j, Measurable (charge j))
    (hcond : ∀ j : ℕ, ∀ C : Set S, MeasurableSet C →
      (∫⁻ ω in alive j ∩ (X j ⁻¹' C), charge j ω ∂μ) =
      ∫⁻ ω in alive j ∩ (X j ⁻¹' C), ENNReal.ofReal (c (X j ω)) ∂μ)
    (n : ℕ) :
    (∫⁻ ω, ∑ j ∈ Finset.range n, (alive j).indicator (charge j) ω ∂μ) =
      ENNReal.ofReal (∑ j ∈ Finset.range n, u ⬝ᵥ (M^j *ᵥ c)) := by
  have hn (j : ℕ) : 0 ≤ u ⬝ᵥ (M^j *ᵥ c) := by
    rw [dotProduct_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (vec_nn M u h.nn h.pos j i) (hc i)
  rw [h.start.cost charge (fun _ i => ENNReal.ofReal (c i)) hb
    (fun _ => measurable_of_countable _) hcond n,ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_mulVec]
  exact measure_row (vec_nn M u h.nn h.pos j) (atom_step h.nn h.pos h.atom h.init j) c hc

theorem expenditure (prep : Ω → ℝ≥0∞) (b : I → S → ℝ)
    (hE : MeasurableSet E) (ha : Measurable prep)
    (h : ∀ i, Observed ((ν i).restrict E) X alive (J i) (P i) (v i))
    (hc : ∀ i, 0 ≤ b i) (hb : ∀ j, Measurable (charge j))
    (hcond : ∀ i, ∀ j : ℕ, ∀ C : Set S, MeasurableSet C →
      (∫⁻ ω in alive j ∩ (X j ⁻¹' C), charge j ω ∂(ν i).restrict E) =
      ∫⁻ ω in alive j ∩ (X j ⁻¹' C), ENNReal.ofReal (b i (X j ω)) ∂(ν i).restrict E)
    (n : ℕ) :
    (∫⁻ ω, total E charge alive prep n ω ∂starts π ν) =
      ∑' i, π i * ((∫⁻ ω, prep ω ∂ν i) +
        ENNReal.ofReal (∑ j ∈ Finset.range n, v i ⬝ᵥ ((P i)^j *ᵥ b i))) := by
  rw [starts,lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,smul_eq_mul]
  simp only [total,lintegral_add_left ha,
    lintegral_indicator hE,cumulative charge (b i) (h i) (hc i) hb (hcond i) n]

end RenewableSelfRevision.Counting
