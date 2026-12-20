import RenewableSelfRevision.Spill.Baseline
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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)
variable {size : V → ℝ} {K : ℝ} (hg : Joint.Gauge size K)

include hy he hL hd hr hg in
theorem marked :
    Upper.Bounds Q.weightPath (Joint.counted Q Y P service size) 0
      (-Joint.cost Q o Y P ℓ D) := by
  let F := Joint.counted Q Y P service size
  have hp : Factor Q Q.weightPath F 0 0 0 := by
    intro b ε _ _ i w _
    simp
  have hn : normalization Q Q.weightPath F 0 0 0 := by
    intro b ε _ _ i w _
    simp
  rw [Joint.cost,neg_neg]
  refine ⟨Q.weightPath_nn,Joint.tolerance Q Y P service size,fun r h => ?_,fun r h => ?_⟩
  · apply Joint.upper_estimate Q o Y R ℓ P hy he hd _ hr.vanish hr.nonneg hp
      (Joint.all_prices Q Y P service size hg) h
    filter_upwards [hr.outer] with B hB
    exact fun _ _ i w ha hf => hB i w ha hf.1
  apply Joint.lower_estimate Q o Y L R ℓ P hy hL he hd _ hr.vanish hr.nonneg hn h
  filter_upwards [hr.inner] with B hB
  exact fun _ _ i w ha hm h₁ h₂ h₃ => ⟨hB i w ha h₁ h₂ h₃,(hg.small _).trans hm⟩

include hy he hL hd hr hg in
theorem increment (j : ℝ → S) :
    let a := fun B => gammaSup Q.weightPath (fun B _ => service B) (j B) B
    let b := fun B => gammaInf Q.weightPath (fun B _ => service B) (j B) B
    let c := fun B => gammaSup Q.weightPath (Joint.counted Q Y P service size) (j B) B
    let d := fun B => gammaInf Q.weightPath (Joint.counted Q Y P service size) (j B) B
    let x := extra (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P
    (∀ᶠ B in atTop, finiteRate (a B) ∧ finiteRate (b B) ∧ finiteRate (c B) ∧ finiteRate (d B)) ∧
    Tendsto (fun B => B^2*((a B).toReal-(c B).toReal)) atTop (𝓝 x) ∧
    Tendsto (fun B => B^2*((b B).toReal-(d B).toReal)) atTop (𝓝 x) := by
  have h := baseline Q o Y service L R ℓ hy hL he hd hr
  have m := marked Q o Y service L R ℓ hy hL he hd hr P hg
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.finite,m.finite] with B a b
    exact ⟨(a _).1,(a _).2,b _⟩
  · simpa only [neg_neg,zero_sub,mul_neg,neg_sub_neg,mul_sub,extra_cost] using
      ((m.capacity j).1.sub (h.capacity j).1)
  simpa only [neg_neg,zero_sub,mul_neg,neg_sub_neg,mul_sub,extra_cost] using
    ((m.capacity j).2.sub (h.capacity j).2)

end RenewableSelfRevision.Spill
