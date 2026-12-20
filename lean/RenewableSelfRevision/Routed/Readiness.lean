import RenewableSelfRevision.Routed.Lines

/-! The physical history is funded on every port, including discards and
replacements. The extra readiness test observes the inherited critical
deficits at each boundary and at any prescribed interior checkpoints.
The set of checkpoints need not be invariant under transport, since the
deficits themselves use transported labels. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve
open scoped Classical
variable {S A V : Type*} [Fintype S] [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S)

abbrev State := CriticalLine R o → ℝ
abbrev Observations := R.Lift o → List A → A → Set (CriticalLine R o → ℕ)

def observed (check : Observations R o) (D : Set (State R o))
    (B : ℝ) (z : R.Lift o) (w : List A) : Prop :=
  (R.lifted o).endpoints (critical R o) (inRegion D B) 0 z w ∧
  ∀ u a v, w = u ++ a::v → ∀ k ∈ check z u a,
    inRegion D B (inside (critical R o) ((R.lifted o).balances (critical R o) 0 z u)
      ((R.lifted o).last z u) a k)

def service (check : Observations R o) (test : ℝ → Set (State R o))
    (B : ℝ) (z : R.Lift o) (w : List A) : Prop :=
  R.paid B (R.mode o z) (fun _ => B) w ∧ observed R o check (test B) B z w

def dilation {ι : Type*} (D : Set (ι → ℝ)) (b : ℝ) : Set (ι → ℝ) :=
  {x | inRegion D b x}

theorem scaled {ι : Type*} (D : Set (ι → ℝ)) (b B : ℝ) (x : ι → ℝ) :
    inRegion (dilation D b) B x ↔ inRegion D (b*B) x := by
  constructor
  · rintro ⟨y,⟨g,hg,h⟩,he⟩
    refine ⟨g,hg,fun j => ?_⟩
    rw [he,h]; ring
  · rintro ⟨g,hg,h⟩
    refine ⟨fun j => b*g j,⟨g,hg,fun _ => rfl⟩,fun j => ?_⟩
    rw [h]; ring

theorem unit_dilation {ι : Type*} (D : Set (ι → ℝ)) : dilation D 1 = D := by
  ext x
  constructor
  · rintro ⟨g,hg,h⟩
    exact (show x = g by funext i; simpa using h i) ▸ hg
  · exact fun h => ⟨x,h,fun _ => (one_mul _).symm⟩

theorem region_mono {ι : Type*} {D G : Set (ι → ℝ)} (h : D ⊆ G) (B : ℝ) {x : ι → ℝ}
    (hx : inRegion D B x) : inRegion G B x := by
  obtain ⟨g,hg,he⟩ := hx
  exact ⟨g,h hg,he⟩

variable (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {e : ℝ → ℝ}

structure Approximation (e : ℝ → ℝ) : Prop where
  vanish : Tendsto e atTop (𝓝 0)
  nonneg : ∀ᶠ B in atTop, 0 ≤ e B
  inner : ∀ᶠ B in atTop, dilation D (1-e B) ⊆ test B
  outer : ∀ᶠ B in atTop, test B ⊆ dilation D (1+e B)

theorem exact_test : Approximation R o (fun _ => D) D (fun _ => 0) := by
  refine ⟨tendsto_const_nhds,Eventually.of_forall fun _ => le_rfl,?_,?_⟩ <;>
    exact Eventually.of_forall fun _ => by simp [unit_dilation]

theorem bracket (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (ht : Approximation R o test D e) :
    Readiness (R.lifted o) (service R o check test) (surplus R o) (critical R o) D e := by
  refine ⟨ht.vanish,ht.nonneg,?_,?_⟩
  · filter_upwards [ht.outer] with B hb
    intro z w _ hs
    exact ⟨0,le_rfl,fun u v he => (scaled ..).mp (region_mono hb B (hs.2.1 u v he))⟩
  · filter_upwards [ht.inner,funding R o hcut hmean] with B hb hf
    intro z w ha hl hc hs
    refine ⟨hf z w ha hl hc,fun u v he =>
      region_mono hb B ((scaled ..).mpr (hs.1 u v he)),?_⟩
    exact fun u a v he k _ => region_mono hb B ((scaled ..).mpr (hs.2 u a v he k))

end RenewableSelfRevision.Routed
