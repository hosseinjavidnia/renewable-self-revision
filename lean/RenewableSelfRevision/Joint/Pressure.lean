import RenewableSelfRevision.Joint.Split
import RenewableSelfRevision.Coefficient.Partition
import RenewableSelfRevision.Coefficient.Reindex
import RenewableSelfRevision.Upper.Strict

/-! No chosen split is part of the hypothesis of the coefficient formula.
The joint price minimizes over every linear tilt of the specified current. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology
open scoped Classical InnerProductSpace
variable {S A κ ι E V : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  {D : Set (ι → ℝ)} {γ D₀ K₀ r base : ℝ}
  {F : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ} {e : ℝ → ℝ}

structure Geometry (D : Set (ι → ℝ)) (γ : ℝ) : Prop where
  convex : Convex ℝ D
  down : Downward D
  box : (fun _ => γ) ∈ D
  cap : ∀ g ∈ D, ∀ j, g j ≤ 1
  nn : ∀ g ∈ D, 0 ≤ g
  pos : 0 < γ
  compact : IsCompact D

def pressureAt (D : Set (ι → ℝ)) (z : V) :=
  Upper.fullPressure (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) (priceMap P z)

def threshold (D : Set (ι → ℝ)) := ⨅ z, pressureAt Q o Y ℓ P D z

omit [FiniteDimensional ℝ V] in
theorem pressure_lower_bound (hd : Geometry D γ) :
    BddBelow (Set.range (pressureAt Q o Y ℓ P D)) :=
  pressure_bddBelow (Upper.resources (ContinuousLinearMap.pi ℓ)) (lawMap Q o Y)
    (priceMap P) (Upper.region_down D hd.down) (Upper.region_nonneg D hd.nn)
    (Upper.region_closed D hd.compact.isClosed) hd.pos hd.box

theorem lower_estimate
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Geometry D γ)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L P R D F B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : normalization Q p F base D₀ K₀)
    (hr : r < threshold Q o Y ℓ P D) :
    Upper.OrderedLower p F base r := by
  let f := Coefficient.partition ℓ (lawMap Q o Y) P
  have hh : threshold Q o Y ℓ P D =
      jointRate (ℓ ∘ f) (lawMap Q o Y) P (reindex f D) :=
    jointRate_reindex ℓ (lawMap Q o Y) f P D
  rw [hh] at hr
  exact split_lower Q o Y L (R ∘ f) (ℓ ∘ f) P (partition_split ..) hy hL
    (fun j => he (f j)) (reindex_convex f hd.convex) (reindex_down f hd.down)
    (reindex_box f hd.box) (reindex_cap f hd.cap) (reindex_nonneg f hd.nn) hd.pos
    (reindex_compact f hd.compact) (htest.mono (fun _ => relabel_sufficient Q Y L P R f))
    he' hn hp hr

omit [FiniteDimensional ℝ V] in
theorem upper_estimate
    (hy : Q.center o (Q.row Y) = 0) (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hd : Geometry D γ)
    (htest : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w → F B ε i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion D ((1+e B)*B)) x i w)
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : Upper.Factor Q p F base D₀ K₀)
    (hm : ∀ z, ∃ d, Upper.Current Q Y (priceMap P z) F d)
    (hr : threshold Q o Y ℓ P D < r) :
    Upper.Ordered p F base r := by
  obtain ⟨z,hz⟩ := (ciInf_lt_iff (pressure_lower_bound Q o Y ℓ P hd)).mp hr
  obtain ⟨d,hz'⟩ := hm z
  obtain ⟨η,hl,hh⟩ := Q.outer_inclusion o Y R ℓ hd.cap hd.down hd.nn he he' hn htest
  exact Upper.pressure_upper Q o Y (ContinuousLinearMap.pi ℓ) (priceMap P z) D hp hz' hy
    hd.down hd.nn hd.compact.isClosed hd.pos hd.box (fun T _ => ⟨η,hl,hh T⟩) hz

end RenewableSelfRevision.Joint
