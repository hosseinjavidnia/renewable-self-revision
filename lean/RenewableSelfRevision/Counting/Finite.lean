import RenewableSelfRevision.Counting.Tail
import RenewableSelfRevision.Counting.Resolvent
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Conversion from the general stopping law to an actual finite matrix.
Nothing is renormalised upon completion. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (K : ℕ → Kernel S S) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)
open scoped Matrix.Norms.Operator
open Matrix
variable [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) (u : S → ℝ)

def finish (u : S → ℝ) (M : Matrix S S ℝ) := ∑ j, (u ᵥ* M) j

omit [MeasurableSpace S] in
theorem finish_series (hr : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    HasSum (fun n : ℕ => finish u (M^(n+1))) (finish u (M * (1-M)⁻¹)) := by
  let g : Matrix S S ℝ →+ ℝ :=
    { toFun := finish u
      map_zero' := by simp [finish]
      map_add' := by intro x y; simp [finish,vecMul_add,Finset.sum_add_distrib] }
  have hc : Continuous g := by
    change Continuous (finish u)
    unfold finish
    simp only [vecMul,dotProduct]
    fun_prop
  exact (positive_series M hr).map g hc

omit [MeasurableSpace S] in
theorem vec_nn (hn : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i) (n : ℕ) (j : S) :
    0 ≤ (u ᵥ* M^n) j := by
  induction n generalizing j with
  | zero => simpa using hu j
  | succ n ih =>
    rw [pow_succ,← vecMul_vecMul,vecMul,dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hn i j)

variable [MeasurableSingletonClass S] {M u} {ν : Measure S} {k : Kernel S S}

theorem atom_step (hn : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i)
    (hk : ∀ i j, k i {j} = ENNReal.ofReal (M i j))
    (hν : ∀ i, ν {i} = ENNReal.ofReal (u i)) (n : ℕ) (j : S) :
    product (fun _ => k) ν n {j} = ENNReal.ofReal ((u ᵥ* M^n) j) := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero,vecMul_one]
    exact hν j
  | succ n ih =>
    rw [product_step,Measure.bind_apply (measurableSet_singleton _) k.measurable.aemeasurable,
      lintegral_fintype,pow_succ,← vecMul_vecMul,vecMul,dotProduct,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (vec_nn M u hn hu n i) (hn i j))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ih,hk,ENNReal.ofReal_mul (vec_nn M u hn hu n i),mul_comm]

theorem finite_product (hn : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i)
    (hk : ∀ i j, k i {j} = ENNReal.ofReal (M i j))
    (hν : ∀ i, ν {i} = ENNReal.ofReal (u i)) (n : ℕ) :
    product (fun _ => k) ν n univ = ENNReal.ofReal (finish u (M^n)) := by
  have he := lintegral_fintype (μ:=product (fun _ => k) ν n) (fun _ => 1)
  simpa only [lintegral_const,one_mul,atom_step hn hu hk hν,finish,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => vec_nn M u hn hu n i)] using he

variable {μ X alive}
theorem mean (h : Restart μ (fun _ => k) X alive)
    (hn : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i)
    (hk : ∀ i j, k i {j} = ENNReal.ofReal (M i j))
    (hν : ∀ i, (μ.map (X 0)) {i} = ENNReal.ofReal (u i))
    (hr : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    (∫⁻ ω, number alive ω ∂μ) = ENNReal.ofReal (finish u (M * (1-M)⁻¹)) := by
  have hs := finish_series M u hr
  rw [h.expected,← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (f:=fun n : ℕ => finish u (M^(n+1)))
    (fun n => Finset.sum_nonneg (fun j _ => vec_nn M u hn hu (n+1) j)) hs.summable]
  exact tsum_congr fun n => finite_product hn hu hk hν (n+1)

end RenewableSelfRevision.Counting
