import RenewableSelfRevision.Coefficient.Partition
import RenewableSelfRevision.Coefficient.Equality

/-!
# Invariance of full survival and pressure under coordinate reindexing

The path events coincide pointwise, including at the boundary of the region.
The pressure identity therefore holds without any regularity hypotheses on D.
-/

namespace RenewableSelfRevision.Coefficient
open Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave RenewableSelfRevision.Upper
open scoped NNReal

variable {ι E κ κ' V : Type*} (e : κ' ≃ κ) {D : Set (κ → ℝ)}

def reindex (D : Set (κ → ℝ)) : Set (κ' → ℝ) :=
  {v | v ∘ e.symm ∈ D}

theorem mem_reindex {x : κ → ℝ} : x ∘ e ∈ reindex e D ↔ x ∈ D := by
  simp [reindex, Function.comp_assoc]

theorem reindex_closed (hc : IsClosed D) : IsClosed (reindex e D) :=
  hc.preimage (continuous_pi fun j => continuous_apply (e.symm j))

theorem reindex_compact (hk : IsCompact D) : IsCompact (reindex e D) := by
  have he : reindex e D = (fun x => x ∘ e) '' D := by
    ext x
    constructor
    · intro hx
      exact ⟨x ∘ e.symm,hx,by ext i; simp⟩
    · rintro ⟨y,hy,rfl⟩
      exact (mem_reindex e).mpr hy
  rw [he]
  exact hk.image (continuous_pi fun j => continuous_apply (e j))

theorem reindex_convex (hD : Convex ℝ D) : Convex ℝ (reindex e D) :=
  hD.linear_preimage (LinearMap.funLeft ℝ ℝ e.symm)

theorem reindex_down (hd : Downward D) : Downward (reindex e D) :=
  fun _ hx _ hy h => hd _ hx _ (fun j => hy (e.symm j)) (fun j => h (e.symm j))

theorem reindex_nonneg (hn : ∀ g ∈ D, 0 ≤ g) : ∀ g ∈ reindex e D, 0 ≤ g :=
  fun g hg i => by simpa using hn (g ∘ e.symm) hg (e i)

theorem reindex_box {γ : ℝ} (hg : (fun _ => γ) ∈ D) :
    (fun _ => γ) ∈ reindex e D := hg

theorem reindex_cap {B : ℝ} (hb : ∀ g ∈ D, ∀ i, g i ≤ B) :
    ∀ g ∈ reindex e D, ∀ i, g i ≤ B :=
  fun g hg i => by simpa using hb (g ∘ e.symm) hg (e i)

variable [Fintype κ] [Fintype κ'] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : κ → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)

/-- The all-reflected event under any labelling. -/
def allEvent (ℓ : κ → E →L[ℝ] ℝ) (D : Set (κ → ℝ)) (T : ℝ) :=
  continuousEvent (uses (resources (ContinuousLinearMap.pi ℓ))) (region D) T default

omit [Fintype κ] [Fintype κ'] in
theorem allEvent_reindex (D : Set (κ → ℝ)) (T : ℝ) :
    allEvent ℓ D T = allEvent (ℓ ∘ e) (reindex e D) T := by
  ext w
  have he (t : ℝ) :
      (fun j => mixedPath (default : Empty → ℝ)
        (uses (resources (ContinuousLinearMap.pi (ℓ ∘ e))) w) t (.inr j)) ∘ e.symm =
      (fun j => mixedPath (default : Empty → ℝ)
        (uses (resources (ContinuousLinearMap.pi ℓ)) w) t (.inr j)) := by
    ext j
    simp [mixedPath, uses, resources]
  apply forall_congr' (fun t => forall_congr' fun _ => ?_)
  exact iff_of_eq (congrArg (fun x => x ∈ D) (he t).symm)

omit [Fintype κ] [Fintype κ'] in
theorem fullMass_reindex (D : Set (κ → ℝ)) (T : ℝ) :
    fullMass (ContinuousLinearMap.pi ℓ) D L g T =
      fullMass (ContinuousLinearMap.pi (ℓ ∘ e)) (reindex e D) L g T := by
  have he := allEvent_reindex e ℓ D T
  unfold allEvent at he
  simp only [fullMass, sectionSup, ciSup_unique, sectionMass]
  exact congrArg (fun A : Set C(ℝ≥0,E) =>
    ∫ w, A.indicator (fun p => Real.exp (mark g T p)) w ∂law L) he

omit [Fintype κ] [Fintype κ'] in
theorem fullPressure_reindex (D : Set (κ → ℝ)) :
    fullPressure (ContinuousLinearMap.pi ℓ) D L g =
      fullPressure (ContinuousLinearMap.pi (ℓ ∘ e)) (reindex e D) L g := by
  unfold fullPressure pressure
  refine iInf_congr fun t => ?_
  rw [show sectionSup (resources (ContinuousLinearMap.pi ℓ)) g L (region D) t.val =
    _ from fullMass_reindex e ℓ L g D t.val]
  rfl

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype κ] [Fintype κ'] in
theorem jointRate_reindex {I F : Type*} (f : I ⊕ F ≃ κ)
    (H : E →L[ℝ] V) (D : Set (κ → ℝ)) :
    (⨅ z : V, fullPressure (ContinuousLinearMap.pi ℓ) D L (priceMap H z)) =
      jointRate (ℓ ∘ f) L H (reindex f D) :=
  iInf_congr fun _ => fullPressure_reindex f ℓ L _ D

end RenewableSelfRevision.Coefficient


