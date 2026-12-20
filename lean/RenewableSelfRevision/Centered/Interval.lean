import RenewableSelfRevision.Centered.Return
import RenewableSelfRevision.Multiplier.Limits

/-! Second proof with exactly the hypotheses of Multiplier.vector_limits. -/
noncomputable section
namespace RenewableSelfRevision.Centered
open Markov Markov.Law Coefficient Lower Joint Upper Service Wiener Filter Topology Real Multiplier
open scoped Classical InnerProductSpace
variable {S A Z E V κ : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law Z A) (o : Z) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (service : ℝ → Z → List A → Prop) (size : V → ℝ)
  (L : κ → Z → A → List ℝ) (R : Unit → Z → A → List ℝ)
  (ℓ : Unit → E →L[ℝ] ℝ) {k : ℝ} {e : ℝ → ℝ}

theorem alternative
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hg : Gauge size k) (hr : Readiness Q service L R (box Unit) e)
    (hc : circulating Q R) (j : ℝ → Z) :
    Limits (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (coefficient (lawVariance Q o Y ℓ) (lawFraction Q o Y ℓ P)) j := by
  rw [coefficient,← scalar_cost Q o Y ℓ P (variance_positive Q o Y ℓ R he hc)]
  obtain ⟨_,hu,hp⟩ := bounded_weights Q Y P M f J t r service size hl hg
  have h : Bounds (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (threshold Q o Y ℓ P (box Unit)) := by
    refine ⟨fun i w => M.weight_nn _ _,tolerance Q Y P service size,fun _ h => ?_,fun _ h => ?_⟩
    · apply upper_estimate Q o Y R ℓ P hy he box_geometry _ hr.vanish hr.nonneg hu
        (all_prices Q Y P service size hg) h
      filter_upwards [hr.outer] with B hB
      exact fun _ _ i w ha hf => hB i w ha hf.1
    · apply interval_lower Q o Y P L R ℓ hy hL he _ hr.vanish hr.nonneg hp h
      filter_upwards [hr.inner] with B hB
      exact fun _ _ i w ha hm h1 h2 h3 => ⟨hB i w ha h1 h2 h3,(hg.small _).trans hm⟩
  have hs := Joint.strict Q o Y R ℓ P box_geometry he hc
  exact ⟨neg_pos.mpr hs,h.finite,(h.capacity j).1,(h.capacity j).2,h.doubling hs j⟩

end RenewableSelfRevision.Centered
