import RenewableSelfRevision.Lower.Relabel
import RenewableSelfRevision.Join.Return
import RenewableSelfRevision.Upper.Capacity

/-! A complete lower estimate for a fixed choice of forced and free lines. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology
open scoped Classical InnerProductSpace
variable {S A κ I F E V : Type*} [Fintype S] [Fintype A] [Fintype I] [Fintype F] [Fintype κ]
  [DecidableEq I] [DecidableEq F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  (R : I ⊕ F → S → A → List ℝ)
  (ℓ : I ⊕ F → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  {D : Set (I ⊕ F → ℝ)} {γ D₀ K₀ r base : ℝ}
  {F₀ : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ} {e : ℝ → ℝ}

theorem split_lower
    (hs : driverSplit ℓ (lawMap Q o Y) P)
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hnn : ∀ g ∈ D, 0 ≤ g) (hγ : 0 < γ) (hk : IsCompact D)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L P R D F₀ B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : normalization Q p F₀ base D₀ K₀)
    (hr : r < jointRate ℓ (lawMap Q o Y) P D) :
    Upper.OrderedLower p F₀ base r :=
  conclude Q o Y L R ℓ P hy hL he hc hg hb hu hnn hγ htest he' hn hp
    (fun _ => Join.joint_return Q o (Q.correct o Y) ℓ P hs hc hg hnn hu hk hγ hb) hr

end RenewableSelfRevision.Joint
