import RenewableSelfRevision.HistoricalFieldForward.Sectors

/-! Continuity of bounded observables, plus the time integral form of any
continuous right derivative. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

theorem integrate {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 + ∫ s in Ioc 0 t, g s := by
  let G (t : ℝ) := ∫ s in (0:ℝ)..t, g s
  have he (t) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hh (u) (hu : u ∈ Ico 0 t) : HasDerivWithinAt (f-G) 0 (Ici u) u := by
    simpa using (hd u hu.1).sub (he u).hasDerivWithinAt
  have e := constant_of_has_deriv_right_zero (hf.sub hc).continuousOn hh t
    (right_mem_Icc.mpr ht)
  simpa [G,intervalIntegral.integral_of_le ht,sub_eq_iff_eq_add] using e

namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

theorem time_test (x : E) {f : E → ℂ} (hf : Test f) (hc : Continuous f) :
    Continuous (fun t => mean C G b m c f t x) := by
  have he (t) : mean C G b m c f t x =
      ∫ w, eval C G b m c f t ((0,w),x) ∂Noise.law ι :=
    Average.physical S _ x t hf
  rw [funext he]
  exact continuous_of_dominated (bound:=fun _ => 1)
    (fun t => (remainder C G b m c x t hf).1.1.aestronglyMeasurable)
    (fun t => Eventually.of_forall (remainder C G b m c x t hf).1.2)
    (integrable_const _) (Eventually.of_forall fun w =>
      Hold.cont L (C.regular G b m c) (lift_test hf) (hc.comp continuous_snd) ((0,w),x))

theorem time (x : E) {f : E → ℂ} (hc : Continuous f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) :
    Continuous (fun t => mean C G b m c f t x) := by
  have hp : 0 < B+1 := by linarith [hb x,norm_nonneg (f x)]
  let g (y : E) := (B+1)⁻¹ • f y
  have cg : Continuous g := continuous_const.smul hc
  have hg : Test g := by
    refine ⟨cg.measurable,fun y => ?_⟩
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    linarith [hb y]
  have e (t) : mean C G b m c f t x = (B+1) • mean C G b m c g t x := by
    unfold mean g
    rw [integral_smul,smul_inv_smul₀ hp.ne']
  rw [funext e]
  exact continuous_const.smul (time_test C G b m c x hg cg)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
