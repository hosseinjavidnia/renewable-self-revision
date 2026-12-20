import RenewableSelfRevision.Multiplier.Law
import RenewableSelfRevision.Multiplier.Range

/-!
# Identification with the covariance formula

The Gram operator of the price vectors is the mark covariance operator.
The covariance vector is in its range. The displayed inverse therefore
acts on exactly the supported directions, even with zero mark variance.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Markov Markov.Law Coefficient Lower Joint Upper Service Wiener
open scoped Classical InnerProductSpace

variable {S A E V : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : Unit → E →L[ℝ] ℝ) (P : E →L[ℝ] V)

abbrev lawPrices := prices (lawMap Q o Y) P
abbrev lawUse := resource (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)
abbrev lawVector := covector (lawPrices Q o Y P) (lawUse Q o Y ℓ)
abbrev lawGram := nonsingular (lawPrices Q o Y P)

theorem gram_covariance (z w : V) :
    ⟪gram (lawPrices Q o Y P) z,w⟫_ℝ =
      covariance Q o Y (priceMap P z) (priceMap P w) := by
  rw [gram_eval,real_inner_comm]
  exact (coefficients_inner (lawMap Q o Y) (priceMap P z) (priceMap P w)).trans
    (Joint.drift_eval Q o Y _ _)

theorem vector_covariance (z : V) :
    ⟪(lawVector Q o Y ℓ P : V),z⟫_ℝ = Joint.cross Q o Y ℓ P z () := by
  change ⟪(lawPrices Q o Y P).adjoint (lawUse Q o Y ℓ),z⟫_ℝ = _
  rw [LinearMap.adjoint_inner_left]
  exact law_cross Q o Y ℓ P z

omit [FiniteDimensional ℝ E] in
theorem lawFraction_formula :
    lawFraction Q o Y ℓ P =
      ⟪lawVector Q o Y ℓ P,(lawGram Q o Y P).symm (lawVector Q o Y ℓ P)⟫_ℝ /
        lawVariance Q o Y ℓ := by
  rw [lawVariance,← resource_norm (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)]
  exact fraction_inverse (lawPrices Q o Y P) (lawUse Q o Y ℓ)

omit [FiniteDimensional ℝ V] in
theorem lawFraction_zero (h : ∀ z, Joint.cross Q o Y ℓ P z () = 0) :
    lawFraction Q o Y ℓ P = 0 := by
  have he : explained (lawPrices Q o Y P) (lawUse Q o Y ℓ) = 0 :=
    (no_prediction _ _).mpr fun z => (law_cross Q o Y ℓ P z).trans (h z)
  exact (congrArg (· / ‖lawUse Q o Y ℓ‖^2) he).trans (zero_div _)

variable (J : E →L[ℝ] ℝ)

theorem scalar_lawFraction :
    lawFraction Q o Y ℓ J =
      covariance Q o Y J (ℓ ()) ^ 2 /
        (lawVariance Q o Y ℓ * covariance Q o Y J J) := by
  have h := scalar_fraction (lawUse Q o Y ℓ) (lawPrices Q o Y J)
  change lawFraction Q o Y ℓ J =
    ⟪lawUse Q o Y ℓ,lawPrices Q o Y J 1⟫_ℝ^2 /
      (‖lawUse Q o Y ℓ‖^2 * ‖lawPrices Q o Y J 1‖^2) at h
  unfold lawUse lawPrices at h
  rw [law_cross,scalar_cross,one_mul,resource_norm,law_mark,markVariance] at h
  have h1 : priceMap J 1 = J := by rw [scalar_price,one_smul]; rfl
  rwa [h1] at h

theorem scalar_zero_variance (h : covariance Q o Y J J = 0) :
    covariance Q o Y J (ℓ ()) = 0 ∧ lawFraction Q o Y ℓ J = 0 := by
  have h1 : priceMap J 1 = J := by rw [scalar_price,one_smul]; rfl
  have hh := cauchy (lawPrices Q o Y J) (lawUse Q o Y ℓ) 1
  unfold lawUse lawPrices at hh
  rw [law_cross,scalar_cross,one_mul,law_mark,markVariance,h1,h,mul_zero] at hh
  exact ⟨sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)),by simp [scalar_lawFraction,h]⟩

end RenewableSelfRevision.Multiplier


