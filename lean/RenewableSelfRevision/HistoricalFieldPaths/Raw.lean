import RenewableSelfRevision.HistoricalFieldPaths.Visible

/-! Projection to the channel and current physical profile, including
the comparison of material hazards and competing marks. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Visible
open HistoricalFieldAudit
variable {K I ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (P : Heat K) (β : ℝ) (g : Profile K) (m : ι → Mode) (φ : ι → Profile K)

variable [SecondCountableTopology K] [T2Space K]
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (C : Channels I) (c : I → ι → ℝ)

abbrev gate := modal μ hk id continuous_id φ
abbrev dynamics := C.law (gate φ μ hk) (P.background β g) m c
abbrev full := C.kernel (gate φ μ hk) (P.background β g) m c
abbrev law := Construction.law C (gate φ μ hk) (P.background β g) m c

def raw (t : ℝ) : Kernel (V I K) (V I K) :=
  ((full P β g m φ μ hk C c t).map (see φ)).comap (choose ι) (choose_cont (ι:=ι)).measurable

instance stochastic (t : ℝ) : IsMarkovKernel (raw P β g m φ μ hk C c t) := by
  let Q := full P β g m φ μ hk C c t
  haveI : IsMarkovKernel (Q.map (see φ)) := Kernel.IsMarkovKernel.map Q (see_cont φ).measurable
  unfold raw
  infer_instance

variable (h : ∀ j, P.Generator (φ j) ((-((m j).a-β)) • φ j))
include h

theorem respects : Fibers.Respects (dynamics P β g m φ μ hk C c) (see φ) := by
  let M := C.marks (gate φ μ hk)
  have he (x y : E I K ι) (e : see φ x = see φ y) :
      M.h x = M.h y ∧ M.d x = M.d y := by
    change C.k (see φ x).1 * occupied μ k (see φ x).2 =
      C.k (see φ y).1 * occupied μ k (see φ y).2 ∧ C.ω (see φ x).1 = C.ω (see φ y).1
    rw [e]
    exact ⟨rfl,rfl⟩
  refine ⟨fun x y e => congrArg₂ (· + ·) (he _ _ e).1 (he _ _ e).2,
    fun x y e w _ _ ht => preserve P β g m φ h c w ht x y e,?_⟩
  intro x y e f hf hi
  have h₁ : see φ (M.progress x) = see φ (M.progress y) := by
    change (C.go (see φ x).1,(see φ x).2) = (C.go (see φ y).1,(see φ y).2)
    rw [e]
  have h₂ : see φ (M.death x) = see φ (M.death y) := by
    change (C.loss (see φ x).1,(see φ x).2) = (C.loss (see φ y).1,(see φ y).2)
    rw [e]
  change (∫⁻ v, f v ∂M.mark x) = ∫⁻ v, f v ∂M.mark y
  rw [M.mark_test _ hf,M.mark_test _ hf,hi _ _ h₁,hi _ _ h₂]
  simp only [Marks.ratio,Marks.rate,(he _ _ e).1,(he _ _ e).2]

theorem quotient (x : E I K ι) {t : ℝ} (ht : 0 ≤ t) :
    raw P β g m φ μ hk C c t (see φ x) =
      (full P β g m φ μ hk C c t x).map (see φ) := by
  rw [raw,Kernel.comap_apply,Kernel.map_apply _ (see_cont φ).measurable]
  exact Fibers.project _ _ (respects P β g m φ μ hk C c h) (see_cont φ).measurable
    _ x (inverse _ _) (Noise.law ι) ht

end Visible

end RenewableSelfRevision.HistoricalFieldPaths
