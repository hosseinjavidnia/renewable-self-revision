import RenewableSelfRevision.Service.Lower
import RenewableSelfRevision.Lower.Conclude

/-! Obtain the uniform lower estimate from the return theorem with trivial
current. The split in this lemma is eliminated by partitioning the driver. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law Coefficient Lower Filter Topology Real
open scoped Classical InnerProductSpace

variable {S A κ I F E : Type*} [Fintype S] [Fintype A] [Fintype I] [Fintype F] [Fintype κ]
  [DecidableEq I] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  (R : I ⊕ F → S → A → List ℝ)
  (ℓ : I ⊕ F → E →L[ℝ] ℝ)
  {D : Set (I ⊕ F → ℝ)} {γ r : ℝ}
  {P : ℝ → S → List A → Prop} {e : ℝ → ℝ}

theorem split_lower
    (hs : driverSplit ℓ (lawMap Q o Y) (0 : E →L[ℝ] ℝ))
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hnn : ∀ g ∈ D, 0 ≤ g) (hγ : 0 < γ) (hk : IsCompact D)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R D
      (fun B _ => P B) B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hr : r < jointRate ℓ (lawMap Q o Y) (0 : E →L[ℝ] ℝ) D) (hr' : r ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      c * Real.exp (n*(r/B^2)) ≤ Q.probability n i (P B i) := by
  obtain ⟨a,ha,hq,δ,hd,hd',hs'⟩ := choose_scale hγ hr
  obtain ⟨c,hc',h⟩ := Join.joint_return Q o (Q.correct o Y) ℓ (0 : E →L[ℝ] ℝ)
    hs hc hg hnn hu hk hγ hb hd hd'
  obtain ⟨T,hT,hcost⟩ := choose_duration hq hc'
  obtain ⟨x,hx,hw⟩ := h T hT
  have hx' : 0 ≤ x := fun i => hnn (Sum.elim x (fun _ => 0)) hx (.inl i)
  have ht : 0 < T+1 := by linarith
  letI : Nonempty (Join.Offset (Join.offsets ℓ (lawMap Q o Y)) F δ) := ⟨Join.origin hd.le⟩
  refine ⟨c * exp (jointRate ℓ (lawMap Q o Y) (0 : E →L[ℝ] ℝ) D * T) / 2,by positivity,?_⟩
  refine finite_window Q o Y L ht (openSet Q o Y ℓ D ht x δ) (Join.update ℓ ht.le)
    R ℓ (Join.start x) hy hL he hc hg hb hu hγ (Join.start_nn x hx' hd.le)
    (certificate Q o Y ℓ D ht x hd.le) htest he' hn (Join.event_open ..)
    (mul_pos hc' (exp_pos _)) ?_ ha (by positivity) hs' hcost hr'
  intro u
  simpa only [norm_zero,zero_div,exp_zero,mul_one,tubeWeight,returnWeight,inner_zero_left]
    using hw u 0

end RenewableSelfRevision.Service
