import RenewableSelfRevision.Spectrum.Observation
import RenewableSelfRevision.Ground.Unique
import RenewableSelfRevision.TraceWalk.Theorem

/-! Payment-constrained current, diagonal resource fluctuations. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι S A E : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t a : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "D" => res Q o Y ℓ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)
local notation "F" => physicalForm Q o Y ℓ h hg

include hg h

omit [MeasurableSpace E] [BorelSpace E] in
theorem unique : ∃! g : Trial G, ∀ j : Trial G, cost v g ≤ cost v j := by
  obtain ⟨g,hg'⟩ := minimizer Q o Y ℓ h hg
  exact ⟨g,hg',fun f hf => Ground.unique_trial hg h.1 f g hf hg'⟩

theorem boundary {g : Trial G} (h0 : ∀ j : Trial G, cost v g ≤ cost v j) :
    IsLeast (Trace.values F (Trace.transpose Q o Y ℓ P) (Trace.remaining Q o Y ℓ P))
      (Joint.cost Q o Y P ℓ G) ∧
    (Joint.cost Q o Y P ℓ G = Joint.loss Q o Y ℓ G 0 ↔
      Trace.transpose Q o Y ℓ P (surface g) = 0) ∧
    ∀ i : ι, Tendsto (fun ε => limUnder atTop (midpointReading Q o Y ℓ G i ε)/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (surface g i)) := by
  refine ⟨formula Q o Y ℓ h hg P,
    Trace.criterion Q o Y ℓ P G F hg h (resolves Q o Y ℓ h hg P) (g:=g) h0 ?_,?_⟩
  · intro f hf
    exact congrArg surface (Ground.unique_trial hg h.1 f g hf h0)
  · exact fun i => observation Q o Y ℓ h hg i (fun f hf => Ground.unique hg h.1 f g hf h0)

variable {κ : Type*} [Fintype κ] [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
  (s : S) (L : ι → S → A → List ℝ) (R : κ → S → A → List ℝ)
  {e : ℝ → ℝ} {M : ℝ → (ι → ℝ) → List A → Prop} (i : ι) {ε : ℝ}

def preparedReading (G : Set (ι → ℝ)) (M : ℝ → (ι → ℝ) → List A → Prop)
    (i : ι) (ε t B : ℝ) :=
  if ht : 0 < t then conditional Q s L R G ht i ε B (M B) else 0

theorem reference {g : Trial G} (h0 : ∀ j : Trial G, cost v g ≤ cost v j)
    (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a))
    (hy : Q.center o (Q.row Y) = 0)
    (hR : ∀ j, Q.center o (Q.row (Law.net (R j))) < 0)
    (hd : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : Prepared Q s L G M e) :
    Tendsto (fun ε => limUnder atTop (fun t =>
      limUnder atTop (preparedReading Q s L R G M i ε t))/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (surface g i)) := by
  have hw := observation Q o Y ℓ h hg i (g:=g) (fun f hf => Ground.unique hg h.1 f g hf h0)
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine congrArg (fun x => x/ε) (congrArg lim (Filter.map_congr ?_))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold preparedReading
  simp only [midpointReading,dif_pos ht]
  exact (conditional_limit Q o s Y L ℓ R hg he ht i hε h hy hR hd hn hp).limUnder_eq.symm




end RenewableSelfRevision.Spectrum
