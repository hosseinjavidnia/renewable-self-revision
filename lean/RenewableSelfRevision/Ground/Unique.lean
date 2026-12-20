import RenewableSelfRevision.Ground.Positive
import RenewableSelfRevision.Joint.Pressure

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

theorem unique (hG : Joint.Geometry G γ) (hv : ∀ i, 0 < v i) (f g : Trial G)
    (hf : ∀ h : Trial G, cost v f ≤ cost v h) (hg : ∀ h : Trial G, cost v g ≤ cost v h) :
    f.amp = g.amp :=
  lowest_unique hv hf hg hG.convex (fun a ha => ⟨hG.nn a ha,hG.cap a ha⟩)
    (fun a ha => hG.down _ hG.box a ha.1 ha.2) hG.pos

theorem trial_eq (h : f.amp = g.amp) : f = g := by
  have he : f.diff = g.diff := by
    funext i
    exact (coord i).grad_unique (f.deriv i) (h.symm ▸ g.deriv i)
  cases f
  cases g
  simp only [Trial.mk.injEq]
  exact ⟨h,he⟩

theorem unique_trial (hG : Joint.Geometry G γ) (hv : ∀ i, 0 < v i) (f g : Trial G)
    (hf : ∀ h : Trial G, cost v f ≤ cost v h) (hg : ∀ h : Trial G, cost v g ≤ cost v h) :
    f = g := trial_eq (unique hG hv f g hf hg)

theorem positive (hG : Joint.Geometry G γ) (hv : ∀ i, 0 < v i) (f : Trial G)
    (hf : ∀ h : Trial G, cost v f ≤ cost v h) :
    ∀ᵐ a ∂volume, a ∈ interior G → 0 < f.amp a := by
  have he := full_support hv hf hG.convex (fun a ha => ⟨hG.nn a ha,hG.cap a ha⟩)
    (fun a ha => hG.down _ hG.box a ha.1 ha.2) hG.pos
  filter_upwards [he,(Lp.coeFn_nonneg f.amp).mpr f.nn] with a hh hn hi
  exact lt_of_le_of_ne hn (hh hi).symm

end RenewableSelfRevision.Ground
