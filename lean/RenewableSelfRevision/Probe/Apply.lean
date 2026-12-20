import RenewableSelfRevision.Probe.Family

/-! Composition with the operating process. The future protocol need not
have the same transition law, covariance, or starting mode as the quiet one.
Only the normalized stock coordinates and their physical boundary are shared. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Upper Markov Markov.Law
open Joint Reserve
open scoped Classical

variable {ι κ S A T : Type*} [Fintype A]
  (Q : Law S A) (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (φ : ℝ → (ι → ℝ) → T → Prop) {G : Set (ι → ℝ)} {γ : ℝ}

/-- Select the actual probe mode at each transaction boundary. Optional
checks inside a transaction may depend on the prefix and substep counters.
An empty set of those checks requires only the transaction boundaries. -/
structure Schedule (ι S A T : Type*) where
  edge : ℝ → S → List A → T
  detail : ℝ → S → List A → A → (ι → ℕ) → Set T

def looks (B : ℝ) (i : T) (x : ι → ℝ) :=
  inRegion {g | g ∈ box ι ∧ φ B g i} B x

def funded_checks (schedule : Schedule ι S A T) (B : ℝ) (i : S) (w : List A) :=
  (∀ j, funded B B (Q.book (L j) i w)) ∧ (∀ j, funded B B (Q.book (R j) i w)) ∧
  (∀ u v, w = u ++ v → looks φ B (schedule.edge B i u) (Q.balances R 0 i u)) ∧
  ∀ u a v, w = u ++ a::v → ∀ k, ∀ t ∈ schedule.detail B i u a k,
    looks φ B t (Markov.Law.inside R (Q.balances R 0 i u) (Q.last i u) a k)

theorem readiness (schedule : Schedule ι S A T) (hg : Geometry G γ)
    (h : brackets G φ) :
    ∃ d, Readiness Q (funded_checks Q L R φ schedule) L R G d := by
  obtain ⟨d,hd,hd'⟩ := approximate hg h
  refine ⟨d,hd,hd'.mono (fun _ hb => hb.1.1.le),?_,?_⟩
  · filter_upwards [hd'] with B hB i w _ hw
    refine ⟨0,le_rfl,fun u v he => (Routed.scaled ..).mp ?_⟩
    exact Routed.region_mono (hB.2 _).2 B (hw.2.2.1 u v he)
  · filter_upwards [hd'] with B hB i w _ hL hR hs
    refine ⟨hL,hR,fun u v he => ?_,fun u a v he k t _ => ?_⟩
    · exact Routed.region_mono (hB.2 _).1 B ((Routed.scaled ..).mpr (hs.1 u v he))
    · exact Routed.region_mono (hB.2 _).1 B ((Routed.scaled ..).mpr (hs.2 u a v he k))

variable {M F E : Type*} [Fintype ι] [Fintype M] [Fintype F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (P : Law M F) (o : M) (Y : M → F → E)
  (W : ι → M → F → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {τ θ : ℝ}

theorem assess (he : ∀ j i a, net (W j) i a = ℓ j (Y i a))
    (ht : 0 < τ) (hy : P.center o (P.row Y) = 0)
    (hv : fluctuates ℓ (P.driver o (P.correct o Y)))
    (hθ : 0 < θ) (hs : θ < response ℓ (P.driver o (P.correct o Y)) τ 0) :
    let D := region (response ℓ (P.driver o (P.correct o Y)) τ) θ
    (∃ γ, Geometry D γ) ∧ brackets D (check (trial P W τ) θ) := by
  have hp := profile ℓ _ hv ht hθ hs
  exact ⟨hp.geometry,hp.bracket (uniform_limit P o Y W ℓ he ht hy hv)⟩

/-- This conclusion supplies both the geometric and pathwise hypotheses
of Joint.inverse_square. Every listed probability is a fresh hypothetical
probe from the actual fill. No actual expenditure is debited for asking if
the probe would pass. -/
theorem critical_readiness
    (schedule : Schedule ι S A M)
    (he : ∀ j i a, net (W j) i a = ℓ j (Y i a))
    (ht : 0 < τ) (hy : P.center o (P.row Y) = 0)
    (hv : fluctuates ℓ (P.driver o (P.correct o Y)))
    (hθ : 0 < θ) (hs : θ < response ℓ (P.driver o (P.correct o Y)) τ 0) :
    let D := region (response ℓ (P.driver o (P.correct o Y)) τ) θ
    (∃ γ, Geometry D γ) ∧
    ∃ d, Readiness Q (funded_checks Q L R (check (trial P W τ) θ) schedule) L R D d := by
  obtain ⟨⟨γ,hg⟩,hb⟩ := assess P o Y W ℓ he ht hy hv hθ hs
  exact ⟨⟨γ,hg⟩,readiness Q L R _ schedule hg hb⟩

end RenewableSelfRevision.Probe
