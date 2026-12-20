import RenewableSelfRevision.JumpAudit.Matrix
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {τ : Ω → ℝ} {F : ℕ → Set X} {R : Ω → Set X}

def inside (A : Set Ω) (R : Ω → Set X) (F : ℕ → Set X) (m : ℕ) :=
  {w | w ∈ A ∧ R w ⊆ F m}

theorem eventually_covers {s : Set X} (hs : s.Finite) (hf : Monotone F)
    (he : ∀ x ∈ s, ∃ m, x ∈ F m) : ∃ m, s ⊆ F m := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨m,hm⟩ := ih (fun x hx => he x (mem_insert_of_mem _ hx))
    obtain ⟨n,hn⟩ := he a (mem_insert _ _)
    exact ⟨max m n,insert_subset (hf (le_max_right _ _) hn)
      (hm.trans (hf (le_max_left _ _)))⟩

structure Trace (μ : Measure Ω) (A : Set Ω) (R : Ω → Set X) (F : ℕ → Set X)
    (τ : Ω → ℝ) : Prop where
  inc : Monotone F
  seen : ∀ m, MeasurableSet (inside A R F m)
  clock : Measurable τ
  positive : ∀ w ∈ A, 0 ≤ τ w
  visits : ∀ᵐ w ∂μ, w ∈ A → (R w).Finite ∧ ∀ x ∈ R w, ∃ m, x ∈ F m

namespace Trace
variable (H : Trace μ A R F τ)
include H

theorem mono : Monotone (inside A R F) := fun _ _ h _ hw => ⟨hw.1,hw.2.trans (H.inc h)⟩

theorem cover : (⋃ m, inside A R F m) =ᵐ[μ] A := by
  filter_upwards [H.visits] with w hw
  refine propext (show w ∈ ⋃ m, inside A R F m ↔ w ∈ A from ?_)
  rw [mem_iUnion]
  refine ⟨fun ⟨_,h⟩ => h.1, fun h => ?_⟩
  obtain ⟨j,hj⟩ := eventually_covers (hw h).1 H.inc (hw h).2
  exact ⟨j,h,hj⟩

theorem all : Tendsto (fun m => μ (inside A R F m)) atTop (𝓝 (μ A)) := by
  rw [←measure_congr H.cover]
  exact tendsto_measure_iUnion_atTop H.mono

theorem cutoff (t : ℝ) :
    Tendsto (fun m => μ (inside A R F m ∩ τ ⁻¹' Iic t)) atTop (𝓝 (μ (A ∩ τ ⁻¹' Iic t))) := by
  rw [←measure_congr (H.cover.inter (EventuallyEq.refl _ _)), iUnion_inter]
  exact tendsto_measure_iUnion_atTop (fun _ _ h => inter_subset_inter_left _ (H.mono h))

theorem age :
    Tendsto (fun m => ∫⁻ w in inside A R F m, ENNReal.ofReal (τ w) ∂μ)
      atTop (𝓝 (∫⁻ w in A, ENNReal.ofReal (τ w) ∂μ)) := by
  rw [←Measure.restrict_congr_set H.cover,exhaust H.seen H.mono
    (show Measurable (fun w => ENNReal.ofReal (τ w)) from H.clock.ennreal_ofReal)]
  exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono_set (H.mono h))

end Trace
end RenewableSelfRevision.JumpAudit
