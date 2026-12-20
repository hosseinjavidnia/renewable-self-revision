import RenewableSelfRevision.Trace.Regression
import RenewableSelfRevision.Multiplier.Covariance

/-! Identify both the transpose of the resource to mark covariance and the
Schur complement at the given tilted law. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Markov Markov.Law Coefficient Lower Multiplier
open scoped InnerProductSpace Classical

variable {F S A E V ι : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)

def variance (i : ι) := Joint.covariance Q o Y (ℓ i) (ℓ i)

abbrev resourceRows (i : ι) := coefficients (lawMap Q o Y) (ℓ i)

abbrev transpose := pull (resourceRows Q o Y ℓ) (lawPrices Q o Y P)

abbrev remaining :=
  residual (resourceRows Q o Y ℓ) (lawPrices Q o Y P) (variance Q o Y ℓ)

def Independent : Prop :=
  (∀ i, 0 < variance Q o Y ℓ i) ∧
  ∀ i j, i ≠ j → Joint.covariance Q o Y (ℓ i) (ℓ j) = 0

omit [Fintype ι] in
theorem rows_inner (i j : ι) :
    ⟪resourceRows Q o Y ℓ i,resourceRows Q o Y ℓ j⟫_ℝ = Joint.covariance Q o Y (ℓ i) (ℓ j) := by
  rw [real_inner_comm]
  exact (coefficients_inner (lawMap Q o Y) (ℓ i) (ℓ j)).trans (Joint.drift_eval Q o Y _ _)

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem rows_price (z : V) (i : ι) :
    ⟪resourceRows Q o Y ℓ i,lawPrices Q o Y P z⟫_ℝ = Joint.cross Q o Y ℓ P z i :=
  (coefficients_inner (lawMap Q o Y) (priceMap P z) (ℓ i)).trans (Joint.drift_eval Q o Y _ _)

theorem transpose_eval (t : ι → ℝ) (z : V) :
    ⟪transpose Q o Y ℓ P t,z⟫_ℝ = ∑ i, t i * Joint.cross Q o Y ℓ P z i := by
  rw [pull_eval]
  simp_rw [rows_price]

theorem gram_eval_law (h : Independent Q o Y ℓ) (z w : V) :
    ⟪gram (remaining Q o Y ℓ P) z,w⟫_ℝ =
      Joint.covariance Q o Y (priceMap P z) (priceMap P w) -
        ∑ i, Joint.cross Q o Y ℓ P z i * Joint.cross Q o Y ℓ P w i / variance Q o Y ℓ i := by
  have hc := residual_covariance (resourceRows Q o Y ℓ) (lawPrices Q o Y P) (variance Q o Y ℓ)
    h.1 (fun i => rows_inner Q o Y ℓ i i)
    (fun i j he => (rows_inner Q o Y ℓ i j).trans (h.2 i j he)) z w
  simp_rw [rows_price,← gram_eval (lawPrices Q o Y P),gram_covariance] at hc
  exact hc

theorem residual_norm (h : Independent Q o Y ℓ) (z : V) :
    ‖remaining Q o Y ℓ P z‖ ^2 = Joint.markVariance Q o Y P z -
      ∑ i, Joint.cross Q o Y ℓ P z i ^ 2 / variance Q o Y ℓ i := by
  rw [← real_inner_self_eq_norm_sq,← gram_eval,gram_eval_law Q o Y ℓ P h]
  simp only [Joint.markVariance,sq]



end RenewableSelfRevision.Trace
