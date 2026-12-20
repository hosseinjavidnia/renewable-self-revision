import RenewableSelfRevision.Spill.Detect
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Coefficient Lower Upper Filter Topology MeasureTheory Real
open scoped Classical InnerProductSpace
variable {κ ι S A E : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (service : ℝ → S → List A → Prop)
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
variable (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
    (hr : Joint.Readiness Q service L R D e)

include hy he hL hd hr in
theorem baseline :
    Upper.Bounds Q.weightPath (fun B _ => service B) 0
      (-Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D) := by
  rw [Joint.cost,neg_neg,zero_price]
  refine ⟨Q.weightPath_nn,fun _ _ _ _ _ _ _ h => h,fun r h => ?_,fun r h => ?_⟩
  · have hh := tail Q o Y service L R ℓ hy he hd hr 0 0 h
    filter_upwards [hh] with B hB
    filter_upwards with ε
    simpa [mass] using hB
  have hh := denominator Q o Y service L R ℓ hy hL he hd hr h
  filter_upwards [hh] with B hB
  filter_upwards with ε
  simpa only [zero_add] using hB

end RenewableSelfRevision.Spill
