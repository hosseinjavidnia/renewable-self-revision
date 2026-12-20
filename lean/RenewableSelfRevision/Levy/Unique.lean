/-
Released under the Apache 2.0 license in LICENSE.
-/
import BrownianMotion.Gaussian.BrownianMotion
import Mathlib.MeasureTheory.Constructions.Projective

/-! Determination of a finite path law, also on noncompact time domains. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open MeasureTheory ProbabilityTheory
variable {T E : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [TopologicalSpace E] [RegularSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure C(T,E)}
    [IsFiniteMeasure μ]

theorem ext_paths_finset
    (h : ∀ s : Finset T, μ.map (fun x (i : s) => x i) = ν.map (fun x (i : s) => x i)) :
    μ = ν := by
  let f : C(T,E) → T → E := fun x => x
  have hf : Measurable f :=
    measurable_pi_iff.mpr ((ContinuousMap.measurable_iff_eval id).mp measurable_id)
  let P (s : Finset T) : Measure (s → E) := μ.map (fun x i => x i)
  have he : μ.map f = ν.map f := by
    refine IsProjectiveLimit.unique (α := fun _ : T => E) (P := P) ?_ ?_
    · intro s
      rw [Measure.map_map _ hf]
      · rfl
      · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
    · intro s
      rw [Measure.map_map _ hf]
      · exact (h s).symm
      · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hm : MeasurableSpace.comap f (inferInstance : MeasurableSpace (T → E)) = (inferInstance : MeasurableSpace C(T,E)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  ext s hs
  have hs' := hm.ge s hs
  obtain ⟨A,hA,rfl⟩ := hs'
  rw [← Measure.map_apply hf hA, ← Measure.map_apply hf hA, he]

theorem ext_paths
    (h : ∀ (n : ℕ) (t : Fin n → T),
      μ.map (fun x i => x (t i)) = ν.map (fun x i => x (t i))) : μ = ν := by
  apply ext_paths_finset
  intro s
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let t : Fin n → T := fun i => e.symm i
  let g : (Fin n → E) → s → E := fun y i => y (e i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hf : Measurable (fun (x : C(T,E)) i => x (t i)) :=
    measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_iff_eval id).mp measurable_id (t i)
  have he := congrArg (Measure.map g) (h n t)
  rw [Measure.map_map hg hf, Measure.map_map hg hf] at he
  simpa only [g, t, Function.comp_def, Equiv.symm_apply_apply] using he

end RenewableSelfRevision.Levy
