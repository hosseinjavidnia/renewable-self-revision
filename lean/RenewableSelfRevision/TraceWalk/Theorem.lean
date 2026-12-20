import RenewableSelfRevision.TraceWalk.WordCond
import RenewableSelfRevision.TraceWalk.Comparison

/-! The two ordered observation limits. At any positive fixed T and width,
the normalized prepared guard converges to the Brownian conditional law and
hence to the displayed ratio of squared survival functions. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable [MeasurableSpace E] [BorelSpace E]
  (R : κ → S → A → List ℝ)
  {G : Set (ι → ℝ)} {γ ε : ℝ} {e : ℝ → ℝ} {P : ℝ → (ι → ℝ) → List A → Prop}
  (hg : Joint.Geometry G γ) (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a))
  (ht : 0 < T) (i : ι) (hε : 0 < ε)
  (h : Trace.Independent Q o Y ℓ) (hy : Q.center o (Q.row Y) = 0)
  (hR : ∀ j, Q.center o (Q.row (Law.net (R j))) < 0)
  (hd : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
  (hp : Prepared Q s L G P e)
variable [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]

include hg he ht i h hy hR hd hn hp

theorem finite_positive :
    ∀ᶠ B in atTop, 0 <
      (finiteLaw Q s G (horizon (T+T) B)).real (keep Q s R B (P B)) := by
  filter_upwards [hp.1,prepared_positive Q o s Y L ℓ R hg he ht i h hy hR hd hn hp]
    with B hm ha
  rw [keep_real Q s R (P B) hm]
  exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos (volume_pos hg).ne' hg.compact.measure_lt_top.ne)) ha

include hε

theorem conditional_limit :
    Tendsto (fun B => conditional Q s L R G ht i ε B (P B)) atTop
      (𝓝 (observed (res Q o Y ℓ) G ht i ε)) := by
  refine (reference_limit Q o s Y L ℓ R hg he ht i hε h hy hR hd hn hp).congr' ?_
  filter_upwards [hp.1] with B hm
  exact (conditional_eq Q s L R hg ht i (P B) hm).symm

theorem conditional_ratio :
    Tendsto (fun B => conditional Q s L R G ht i ε B (P B)) atTop
      (𝓝 (ratio (res Q o Y ℓ) G T i ε)) := by
  rw [← observed_eq _ _ hg h.1 (resource_diagonal Q o Y ℓ h) ht i hε]
  exact conditional_limit Q o s Y L ℓ R hg he ht i hε h hy hR hd hn hp




end RenewableSelfRevision.TraceWalk
