/-
Copyright (c) 2024 Jakob Stiefel. All rights reserved.
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under the Apache 2.0 license in LICENSE.
Adapted from mathlib's FiniteMeasureExt and CharacteristicFunction, and
LévyConvergence at 901a41358322e44c48a679486effd3b34e6d12ed, with a direct
tight-family approximation proof replacing the Prokhorov argument.
-/
import RenewableSelfRevision.Levy.Approx
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
Weak convergence to a specified law from tightness and convergence of
characteristic functions. Includes separating dual families and arbitrary
filters. No subsequence extraction or inversion of distributions is required.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open BoundedContinuousFunction MeasureTheory Filter Real RCLike NormedSpace
open scoped Topology RealInnerProductSpace
variable {ι : Type*} {l : Filter ι}
section Star
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem weak_of_star {𝕜 : Type*} [RCLike 𝕜]
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E))))
    {A : StarSubalgebra 𝕜 (E →ᵇ 𝕜)} (hA : (A.map (toContinuousMapStarₐ 𝕜)).SeparatesPoints)
    (hμ : ∀ g ∈ A, Tendsto (fun n => ∫ x, (g : E →ᵇ 𝕜) x ∂(μ n)) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  let R := (A.restrictScalars ℝ).comap
    (ofRealAm.compLeftContinuousBounded ℝ lipschitzWith_ofReal)
  have hR : (R.map (toContinuousMapₐ ℝ)).SeparatesPoints := by
    rw [RCLike.restrict_toContinuousMap_eq_toContinuousMapStar_restrict]
    exact Subalgebra.SeparatesPoints.rclike_to_real hA
  apply weak_of_real (ht.union isTightMeasureSet_singleton) hR
  intro g hg
  rw [← Filter.tendsto_ofReal_iff' (𝕜 := 𝕜)]
  simp_rw [← integral_ofReal]
  exact hμ _ hg
end Star

section Pairing
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}

/-- A separating bilinear family of probes suffices. -/
theorem weak_of_pairing (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E))))
    {L : E →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hL : Continuous fun p : E × W => L p.1 p.2)
    (hsep : ∀ v ≠ 0, L v ≠ 0)
    (hc : ∀ a : W, Tendsto (fun n => ∫ x, char continuous_probChar hL a x ∂(μ n)) l
      (𝓝 (∫ x, char continuous_probChar hL a x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  refine weak_of_star ht (separatesPoints_charPoly continuous_probChar probChar_ne_one hL hsep) ?_
  intro g hg
  rw [mem_charPoly] at hg
  obtain ⟨w, hw⟩ := hg
  have h_eq (P : Measure E) [IsProbabilityMeasure P] :
      ∫ x, g x ∂P = ∑ a ∈ w.support, w a * ∫ x, char continuous_probChar hL a x ∂P := by
    rw [hw, integral_finset_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      exact integral_const_mul _ _
    · exact fun a _ => Integrable.const_mul
        (BoundedContinuousFunction.integrable P (char continuous_probChar hL a)) _
  simp_rw [h_eq]
  exact tendsto_finset_sum _ (fun a _ => (hc a).const_mul _)

theorem weak_of_charFunDual
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E))))
    (hc : ∀ a : StrongDual ℝ E, Tendsto (fun n => charFunDual (μ n) a) l
      (𝓝 (charFunDual ν a))) : Tendsto μ l (𝓝 ν) := by
  refine weak_of_pairing ht
    (L := isBoundedBilinearMap_apply.symm.toContinuousLinearMap.toLinearMap₁₂)
    isBoundedBilinearMap_apply.symm.continuous ?_ hc
  intro v hv h
  apply hv
  apply NormedSpace.eq_zero_of_forall_dual_eq_zero ℝ
  intro f
  exact DFunLike.congr_fun h f

theorem weak_iff_charFunDual
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E)))) :
    Tendsto μ l (𝓝 ν) ↔ ∀ a : StrongDual ℝ E,
      Tendsto (fun n => charFunDual (μ n) a) l (𝓝 (charFunDual ν a)) :=
  ⟨fun h a => (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (probCharDual a), weak_of_charFunDual ht⟩

end Pairing
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}

theorem weak_of_charFun
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E))))
    (hc : ∀ a : E, Tendsto (fun n => charFun (μ n) a) l
      (𝓝 (charFun ν a))) : Tendsto μ l (𝓝 ν) := by
  simp_rw [charFun_eq_integral_innerProbChar] at hc
  exact weak_of_pairing ht (L := bilinFormOfRealInner) continuous_inner
    (fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩) hc

theorem weak_iff_charFun
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E)))) :
    Tendsto μ l (𝓝 ν) ↔ ∀ a : E,
      Tendsto (fun n => charFun (μ n) a) l (𝓝 (charFun ν a)) := by
  refine ⟨fun h a => ?_, weak_of_charFun ht⟩
  simp_rw [charFun_eq_integral_innerProbChar]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h (innerProbChar a)

end Inner
end RenewableSelfRevision.Levy
