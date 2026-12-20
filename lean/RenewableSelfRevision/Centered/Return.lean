import RenewableSelfRevision.Centered.Direct

/-! Only the unpriced estimate is required in the wholly forced case.
The last unit interval is paid at every join. -/
noncomputable section
namespace RenewableSelfRevision.Centered
open Filter Coefficient LogConcave Service Join Lower Markov Markov.Law
open scoped NNReal Topology Classical
variable {S A κ I F E V : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype I] [Fintype F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : Law S A) (o : S) (Y : S → A → E)
    (R : I ⊕ F → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
    [DecidableEq I] [DecidableEq F]

theorem center_returns (hs : driverSplit R (lawMap Q o Y) P) (hem : IsEmpty I ∨ IsEmpty F)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    returns Q o Y R P (box _) δ := by
  let L := lawMap Q o Y
  have hb := box_geometry (κ:=I ⊕ F)
  obtain ⟨c,hc,h⟩ := priced_return Q o (Q.correct o Y) R _
    (closing_of_split R L P hs) hb.convex hb.down hb.nn hb.cap hb.compact hd hd'
  refine ⟨c,hc,fun T hT => ?_⟩
  obtain ⟨hx,hz⟩ := direct_start R L P hs hem hT
  exact ⟨_,hx,fun u z => (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hz z) hc.le) (Real.exp_nonneg _)).trans
      (h T hT _ hx u z)⟩

variable (L : κ → S → A → List ℝ)
  (J : Unit → S → A → List ℝ)
  (ℓ : Unit → E →L[ℝ] ℝ) {D₀ K₀ r base : ℝ}
  {F₀ : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ} {e : ℝ → ℝ}

theorem interval_lower
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (J j) i a = ℓ j (Y i a))
    (htest : ∀ᶠ B in atTop, sufficient Q Y L P J (box _) F₀ B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : normalization Q p F₀ base D₀ K₀)
    (hr : r < Joint.threshold Q o Y ℓ P (box _)) :
    Upper.OrderedLower p F₀ base r := by
  let f := Coefficient.partition ℓ (lawMap Q o Y) P
  have hh : Joint.threshold Q o Y ℓ P (box Unit) =
      jointRate (ℓ ∘ f) (lawMap Q o Y) P (reindex f (box Unit)) :=
    jointRate_reindex ℓ (lawMap Q o Y) f P _
  have ht := htest.mono (fun _ => relabel_sufficient Q Y L P J f)
  rw [hh,reindexed] at hr
  change ∀ᶠ B in atTop, sufficient Q Y L P (J ∘ f) (reindex f (box Unit)) F₀ B ((1-e B)*B) at ht
  rw [reindexed] at ht
  have hb := box_geometry (κ:={i // supported ℓ (lawMap Q o Y) P i} ⊕
      {i // ¬supported ℓ (lawMap Q o Y) P i})
  exact conclude Q o Y L (J ∘ f) (ℓ ∘ f) P hy hL (fun j => he (f j))
    hb.convex hb.down hb.box hb.cap hb.nn hb.pos ht he' hn hp
    (center_returns Q o Y (ℓ ∘ f) P (partition_split ..) (pure _)) hr

end RenewableSelfRevision.Centered
