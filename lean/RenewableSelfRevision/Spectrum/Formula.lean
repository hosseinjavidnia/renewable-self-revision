import RenewableSelfRevision.Spectrum.Recovery
import RenewableSelfRevision.Energy.Sobolev

/-! No boundary energy identity is assumed. The shifted form is derived
from weighted survival, and the residual covariance can be singular. -/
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

def physicalForm := data hg.compact (fun x hx => hg.nn x hx : G ⊆ quadrant ι)
  hg.pos (box hg) h.1

local notation "F" => physicalForm Q o Y ℓ h hg

include h hg

theorem rate_identity :
    IsGLB (range (Trace.shifted F v m)) (Joint.loss Q o Y ℓ G m) := by
  have he := bill_glb Q o Y ℓ m h hg
  constructor
  · rintro _ ⟨f,rfl⟩
    change Joint.loss Q o Y ℓ G m ≤ bill v m f + factor v m
    exact sub_le_iff_le_add.mp (he.1 (mem_range_self f))
  intro r hr
  have ha : r - factor v m ≤ action Q o Y ℓ G m := by
    refine he.2 ?_
    rintro _ ⟨f,rfl⟩
    exact sub_le_iff_le_add.mpr (hr (mem_range_self f))
  exact (sub_le_sub_iff_right _).mp ha

omit [FiniteDimensional ℝ V] in
theorem resolves : Trace.Resolves Q o Y ℓ P G F :=
  fun _ => rate_identity Q o Y ℓ _ h hg

theorem formula :
    IsLeast (Trace.values F (Trace.transpose Q o Y ℓ P) (Trace.remaining Q o Y ℓ P))
      (Joint.cost Q o Y P ℓ G) :=
  Trace.formula Q o Y ℓ P G F hg h (resolves Q o Y ℓ h hg P)

omit [MeasurableSpace E] [BorelSpace E] in
theorem minimizer : ∃ f : Trial G, ∀ g : Trial G, cost v f ≤ cost v g :=
  Trace.exists_ground F

theorem unpriced {f : Trial G} (hf : ∀ g : Trial G, cost v f ≤ cost v g) :
    Joint.loss Q o Y ℓ G 0 = cost v f := by
  have hh := rate_identity Q o Y ℓ 0 h hg
  have he : Trace.shifted F v 0 = cost v := by
    funext g
    simp [Trace.shifted,physicalForm,data]
  rw [he] at hh
  exact le_antisymm (hh.1 (mem_range_self f)) (hh.2 (by rintro _ ⟨g,rfl⟩; exact hf g))


end RenewableSelfRevision.Spectrum
