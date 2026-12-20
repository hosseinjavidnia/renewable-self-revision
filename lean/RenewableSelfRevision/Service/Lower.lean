import RenewableSelfRevision.Service.Prefix
import RenewableSelfRevision.Lower.Combine

/-! A uniform lower estimate for all word lengths. The row estimate and
the penalty from extension by at most one block share the same constant. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law Coefficient Lower Reserve Filter Topology
variable {S A κ ι X E : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X] [Nonempty X]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {c a r d γ : ℝ}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  (start : X → ι → ℝ) {D : Set (ι → ℝ)}
  {P : ℝ → S → List A → Prop} {e : ℝ → ℝ}

theorem finite_window
    (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hγ : 0 < γ)
    (hstart : ∀ x, 0 ≤ start x) (hw : witnesses Q o Y ht G update ℓ start D d)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R D
      (fun B _ => P B) B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hG : IsOpen G) (hpos : 0 < c)
    (hreturn : ∀ x, c ≤ tubeWeight Q o (Q.correct o Y) ht G (0 : E →L[ℝ] ℝ) x 0)
    (ha : 0 < a) (hd' : 0 ≤ d) (hs : d < (a-1)*γ)
    (hr : T*(r/a^2) < Real.log (c/2)) (hr' : r ≤ 0) :
    ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      (c/2) * Real.exp (n*(r/B^2)) ≤ Q.probability n i (P B i) := by
  obtain ⟨K,hk⟩ := Q.finite_channels o Y R ℓ
  have hmarg := shrink_margin ha hγ hd' hs K hk.pos.le he'
  have hscale := scale_atTop ha
  have hrep := rows_lower Q o (Q.correct o Y) L ht G
    (Q.correct_centered o hy) hL hG hpos hreturn
  filter_upwards [htest,hn,hmarg,scale_margin ha ht hr,
    hscale.eventually (Upper.horizon_positive ht),hscale.eventually hrep,
    hscale.eventually (Q.checks_restore L),eventually_gt_atTop (0:ℝ)] with
    B htestB heB hmargin hcost hN hblock hreset hB n i
  have hcb : (1-e B)*B ≤ B := mul_le_of_le_one_left hB.le (by linarith)
  have hc' : 0 < B/a := div_pos hB ha
  have htest' := unmarked_prefix Q o Y L ht G update R ℓ start hc hg hb hu hk he
    hc' hmargin.1 hcb hmargin.2 (hreset B (hmargin.1.trans hcb)) hstart hw htestB hN n i
  have hρ : 0 < c/2 := by positivity
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (finite_penalty hρ (div_nonpos_of_nonpos_of_nonneg hr' (sq_nonneg _)) hcost n).trans
    ((power_lower Q (Q.correct o Y) L ht G update hρ.le hblock _ (i,x)).trans (htest' x))

end RenewableSelfRevision.Service
