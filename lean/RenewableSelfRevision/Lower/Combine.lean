import RenewableSelfRevision.Lower.Scale

/-! The finite-process lower rate from an open return estimate on path
space. No fixed-capacity interchange with the current tolerance. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Reserve Filter Topology
variable {S A κ ι X E U V W : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X] [Nonempty X]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {c a r d γ b base D₀ K₀ : ℝ}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  (pos : X → U) (H : E →L[ℝ] U)
  (J : E →L[ℝ] V) (P : E →L[ℝ] W)
  (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  (start : X → ι → ℝ) {D : Set (ι → ℝ)}
  {F : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ} {e : ℝ → ℝ}

theorem fixed_window
    (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hγ : 0 < γ)
    (hstart : ∀ x, 0 ≤ start x) (hw : witnesses Q o Y ht G update ℓ start D d)
    (hm : moves Q o (Q.correct o Y) ht G update pos H)
    (hb' : 0 ≤ b) (hz : ∀ x, ‖pos x‖ ≤ b) (hd : decomposes Q o Y H J P)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L P R D F B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : normalization Q p F base D₀ K₀)
    (hG : IsOpen G) (hpos : 0 < c)
    (hreturn : ∀ x z, c * Real.exp (‖z‖ / 2) ≤ tubeWeight Q o (Q.correct o Y) ht G J x z)
    (ha : 0 < a) (hd' : 0 ≤ d) (hs : d < (a-1)*γ)
    (hr : T*(r/a^2) < Real.log (c/2)) :
    Upper.OrderedLower p F base r := by
  obtain ⟨K,hk⟩ := Q.finite_channels o Y R ℓ
  have hmarg := shrink_margin ha hγ hd' hs K hk.pos.le he'
  have hscale := scale_atTop ha
  have hrep := selected_lower Q o (Q.correct o Y) L ht G J update
    (Q.correct_centered o hy) hL hG hpos hreturn
  filter_upwards [htest,hn,hmarg,scale_margin ha ht hr,
    hscale.eventually (Upper.horizon_positive ht),hscale.eventually hrep,
    hscale.eventually (Q.checks_restore L),eventually_gt_atTop (0:ℝ)] with
    B htestB heB hmargin hcost hN hblock hreset hB
  have hcb : (1-e B)*B ≤ B := mul_le_of_le_one_left hB.le (by linarith)
  have hc' : 0 < B/a := div_pos hB ha
  have htest' := finite_test Q o Y L ht G update pos H J P R ℓ start hc hg hb hu hk he
    hc' hmargin.1 hcb hmargin.2 (hreset B (hmargin.1.trans hcb)) hstart hw hm
    hb' hz hd htestB
  obtain ⟨q,hq,hq'⟩ := squeeze hN hcost
  exact restore Q p F hp hB (from_blocks Q F _ hN hpos hblock htest' hq') hq

end RenewableSelfRevision.Lower
