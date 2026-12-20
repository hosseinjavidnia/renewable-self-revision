import RenewableSelfRevision.HistoricalFieldClosure.Determine

/-! Conditional future distribution at every stop for a right-continuous
realization of the deterministic-time transition law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Stopping
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}

open HistoricalFieldAudit
variable [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]

def Realization (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (X : Ω → ℝ → E) (P : ℝ → Kernel E E) :=
  Measurable (Function.uncurry X) ∧
  (∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (X ω) (Ici t) t) ∧
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
    ∀ f : E → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) →
    (∫ ω in A, f (X ω (t+u)) ∂μ) = ∫ ω in A, ∫ z, f z ∂P u (X ω t) ∂μ

theorem strong {P : ℝ → Kernel E E} [∀ t, IsMarkovKernel (P t)] {X : Ω → ℝ → E}
    (h : Realization μ ℱ X P) (u : ℝ) (hu : 0 ≤ u)
    (hP : ∀ f : E → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) →
      Continuous (fun x => ∫ y, f y ∂P u x))
    {τ : Ω → ℝ} {A : Set Ω} (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω) (ha : AtTime ℱ τ A) :
    (μ.restrict A).map (fun ω => X ω (τ ω+u)) =
      (μ.restrict A).bind (fun ω => P u (X ω (τ ω))) := by
  refine restart_law (h.1.comp (measurable_id.prodMk (ht.add_const _)))
    (h.1.comp (measurable_id.prodMk ht)) (P u) A ?_
  intro f hf hx
  let g (x) := ∫ z, f z ∂P u x
  have hg : Continuous g := hP f hf hx
  let F (ω t) := f (X ω (t+u))
  let G (ω t) := g (X ω t)
  have hF : Test (Function.uncurry F) := ⟨hf.measurable.comp
    (h.1.comp (measurable_fst.prodMk (measurable_snd.add_const _))),fun _ => hx _⟩
  have hG : Test (Function.uncurry G) := ⟨hg.measurable.comp h.1,
    fun _ => Test.bounds (f:=f) ⟨hf.measurable,hx⟩ _⟩
  have hc : Right μ F := by
    filter_upwards [h.2.1] with ω hw
    intro t hs
    have e : ContinuousWithinAt (fun s => s+u) (Ici t) t :=
      (continuous_id.add continuous_const).continuousWithinAt
    have ht' := (hw (t+u) (add_nonneg hs hu)).comp (f:=fun s => s+u) e
      (fun s hy => add_le_add_right (show t ≤ s from hy) u)
    exact hf.continuousAt.continuousWithinAt.comp ht' (mapsTo_univ _ _)
  have hd : Right μ G := by
    filter_upwards [h.2.1] with ω hw
    intro t hs
    exact hg.continuousAt.continuousWithinAt.comp (hw _ hs) (mapsTo_univ _ _)
  exact stop hF hG hc hd (fun t hs B he => h.2.2 t u hs hu B he f hf hx) ht hp ha


end Stopping
end RenewableSelfRevision.HistoricalFieldClosure
