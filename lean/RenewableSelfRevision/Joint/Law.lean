import RenewableSelfRevision.Joint.Current

/-! The two iterated exponents and the positive finite cost at a prescribed
current. No time-asymptotic, Gaussian or spectral conclusions enter the
hypotheses. The permitted services are specified by finite-history tests. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology Real Reserve
open scoped Classical InnerProductSpace
variable {S A Z E V κ ι : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z]
  [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law Z A) (o : Z) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (service : ℝ → Z → List A → Prop) (size : V → ℝ)
  (L : κ → Z → A → List ℝ) (R : ι → Z → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) (D : Set (ι → ℝ))
  {γ K : ℝ} {e : ℝ → ℝ}

structure Readiness (e : ℝ → ℝ) : Prop where
  vanish : Tendsto e atTop (𝓝 0)
  nonneg : ∀ᶠ B in atTop, 0 ≤ e B
  outer : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → service B i w →
    ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion D ((1+e B)*B)) x i w
  inner : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w →
    (∀ j, funded B B (Q.book (L j) i w)) →
    (∀ j, funded B B (Q.book (R j) i w)) →
    Q.everyStep R (inRegion D ((1-e B)*B)) 0 i w → service B i w

theorem bounds
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Geometry D γ)
    (hg : Gauge size K) (hr : Readiness Q service L R D e) :
    Upper.Bounds (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (threshold Q o Y ℓ P D) := by
  obtain ⟨_,hu,hp⟩ := bounded_weights Q Y P M f J t r service size hl hg
  refine ⟨fun i w => M.weight_nn _ _, tolerance Q Y P service size,fun _ h => ?_,fun _ h => ?_⟩
  · apply upper_estimate Q o Y R ℓ P hy he hd _ hr.vanish hr.nonneg hu
      (all_prices Q Y P service size hg) h
    filter_upwards [hr.outer] with B hB
    exact fun _ _ i w ha hf => hB i w ha hf.1
  · apply lower_estimate Q o Y L R ℓ P hy hL he hd _ hr.vanish hr.nonneg hp h
    filter_upwards [hr.inner] with B hB
    exact fun _ _ i w ha hm h1 h2 h3 => ⟨hB i w ha h1 h2 h3,(hg.small _).trans hm⟩

def cost := -threshold Q o Y ℓ P D

/-- All starts, including capacity-dependent choices, both time limits and
the large-capacity doubling ratio. Early zero event probabilities have
log rate minus infinity. -/
theorem inverse_square
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Geometry D γ)
    (hg : Gauge size K) (hr : Readiness Q service L R D e)
    (hc : circulating Q R) (j : ℝ → Z) :
    let p := physical M f
    let F := counted Q Y P service size
    let b := basePrice M J t r
    let χ := cost Q o Y P ℓ D
    let d := fun B => b - (Upper.gammaSup p F (j B) B).toReal
    0 < χ ∧
    (∀ᶠ B in atTop, ∀ i, Upper.finiteRate (Upper.gammaSup p F i B) ∧
      Upper.finiteRate (Upper.gammaInf p F i B)) ∧
    Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(b-(Upper.gammaInf p F (j B) B).toReal)) atTop (𝓝 χ) ∧
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4)) := by
  have h := bounds Q o Y P M f J t r service size L R ℓ D hl hy hL he hd hg hr
  have hs := strict Q o Y R ℓ P hd he hc
  exact ⟨neg_pos.mpr hs,h.finite,(h.capacity j).1,(h.capacity j).2,h.doubling hs j⟩

end RenewableSelfRevision.Joint
