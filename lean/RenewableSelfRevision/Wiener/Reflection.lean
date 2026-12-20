import RenewableSelfRevision.Wiener.Project
import RenewableSelfRevision.Coefficient.Reflection

/-! Compact-time reflection is continuous in the path at every evaluation
time. This suffices for closed admissibility tests over *all* times. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open RenewableSelfRevision.Coefficient
open scoped NNReal
variable {κ : Type*} [Fintype κ] {T : ℝ}

def reflectionAt (x : κ → ℝ) (w : C(Time T, κ → ℝ)) (t : Time T) (j : κ) :=
  reflected (x j) (w t j) (Set.range (fun s : Set.Iic t => w s.val j))

omit [Fintype κ] in
theorem prefix_bounded (w : C(Time T, κ → ℝ)) (t : Time T) (j : κ) :
    BddBelow (Set.range (fun s : Set.Iic t => w s.val j)) := by
  letI : CompactSpace (Set.Iic t) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  exact (isCompact_range (by fun_prop)).bddBelow

theorem reflection_lipschitz (x : κ → ℝ) (t : Time T) (j : κ) :
    LipschitzWith 2 (fun w : C(Time T, κ → ℝ) => reflectionAt x w t j) := by
  apply LipschitzWith.of_dist_le_mul
  intro w v
  rw [Real.dist_eq]
  have h (s : Set.Iic t) : |w s.val j - v s.val j| ≤ dist w v := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans (ContinuousMap.dist_apply_le_dist _)
  have he := reflected_lipschitz _ _ (prefix_bounded w t j) (prefix_bounded v t j)
    (show |x j - x j| ≤ 0 by simp) h ⟨t,Set.mem_Iic.mpr (le_refl t)⟩
  rw [zero_add] at he
  simpa only [NNReal.coe_ofNat] using he

@[fun_prop] theorem reflection_continuous (x : κ → ℝ) (t : Time T) :
    Continuous (fun w : C(Time T, κ → ℝ) => reflectionAt x w t) :=
  continuous_pi fun j => (reflection_lipschitz x t j).continuous

def reflectedEvent (T : ℝ) (G : Set (κ → ℝ)) (x : κ → ℝ) :=
  {w : C(Time T, κ → ℝ) | ∀ t, reflectionAt x w t ∈ G}

theorem reflected_closed (T : ℝ) {G : Set (κ → ℝ)} (hG : IsClosed G) (x : κ → ℝ) :
    IsClosed (reflectedEvent T G x) := by
  rw [reflectedEvent,Set.setOf_forall]
  exact isClosed_iInter fun t => hG.preimage (reflection_continuous x t)

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)
    (X : E →L[ℝ] (κ → ℝ)) (hT : 0 ≤ T)

theorem weighted_reflection (g : E →L[ℝ] ℝ) {G : Set (κ → ℝ)}
    (hG : IsClosed G) (x : κ → ℝ) :
    (∫ w in project X T ⁻¹' reflectedEvent T G x, terminalWeight hT g w ∂window L T) =
      Real.exp (T * (energy L g:ℝ) / 2) *
        (window (X.comp L) T).real (translate T (X (drift L g)) ⁻¹' reflectedEvent T G x) :=
  projected_event L X hT g (reflected_closed T hG x).measurableSet

end RenewableSelfRevision.Wiener
