/-
Released under the Apache 2.0 license in LICENSE.
-/
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact containment by bounded Hölder modulus and a fixed initial value. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open Filter
open scoped Topology NNReal
variable {T E : Type*} [MetricSpace T] [NormedAddCommGroup E]

def holderFamily (t₀ : T) (E : Type*) [NormedAddCommGroup E] (A β : ℝ) :
    Set C(T,E) := {x | x t₀ = 0 ∧ ∀ s t, dist (x s) (x t) ≤ A * dist s t ^ β}

theorem compact_holder [CompactSpace T] [ProperSpace E]
    (t₀ : T) (A : ℝ) {β : ℝ} (hb : 0 < β) :
    IsCompact (closure (holderFamily t₀ E A β)) := by
  let S := holderFamily t₀ E A β
  let F : C(T,E) → T → E := fun x => x
  have he : Equicontinuous (F ∘ ((↑) : S → C(T,E))) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => A * r ^ β) ?_ _
      (fun s t x => x.property.2 s t)
    have hcont : Continuous fun r : ℝ => A * r ^ β :=
      continuous_const.mul (continuous_id.rpow_const (by intro; exact .inr hb.le))
    simpa [Real.zero_rpow hb.ne'] using hcont.tendsto 0
  haveI : T2Space (UniformOnFun T E {K : Set T | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion.mpr ⟨Set.univ, isCompact_univ, Set.mem_univ x⟩)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := {K : Set T | IsCompact K}) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => he.equicontinuousOn K) ?_
  intro _ _ s _
  refine ⟨Metric.closedBall 0 (A * dist s t₀ ^ β), isCompact_closedBall _ _, ?_⟩
  intro x hx
  simpa only [Metric.mem_closedBall, F, hx.1] using hx.2 s t₀

theorem holder_from_dense {D : Set T} (hD : Dense D)
    {t₀ : T} (x : C(T,E)) (h₀ : x t₀ = 0)
    {A β : ℝ≥0} (hh : HolderWith A β (fun t : D => x t)) :
    x ∈ holderFamily t₀ E (A : ℝ) (β : ℝ) := by
  refine ⟨h₀, ?_⟩
  intro s t
  have hd : DenseRange (fun i : D => (i : T)) := by
    intro t
    rw [Subtype.range_coe]
    exact hD t
  let p := fun y : T × T => dist (x y.1) (x y.2) ≤ A * dist y.1 y.2 ^ (β : ℝ)
  refine (hd.prodMap hd).induction_on (p := p) (s,t) ?_ (fun y => hh.dist_le y.1 y.2)
  exact isClosed_le ((x.continuous.comp continuous_fst).dist (x.continuous.comp continuous_snd))
    (continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
      (fun _ => .inr β.coe_nonneg)))

end RenewableSelfRevision.Levy
