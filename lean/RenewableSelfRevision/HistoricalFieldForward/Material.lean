import RenewableSelfRevision.HistoricalFieldForward.ClassicalLaw
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Reaction
open HistoricalFieldAudit (Mode)
variable {I X : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (C : Channels I) (G : Gate (X × (Empty → ℝ))) (b : Background X)
    (m : Empty → Mode) (x : State I X Empty)
local notation "E" => State I X Empty
local notation "P" => C.kernel G b m 0

def prob (t : ℝ) (i : I) := ((P) t x).real {y | y.1=i}

theorem reduction (t : ℝ) (ht : 0 ≤ t) (J : Set I) :
    (∫ y, flow C G J y ∂(P) t x) =
    ∑ i, prob C G b m x t i * flow C G J (i,b.step t x.2.1,0) := by
  let d (i : I) := flow C G J (i,b.step t x.2.1,0)
  have hm i : MeasurableSet {y : E | y.1=i} := measurable_fst (measurableSet_singleton i)
  let F (i : I) := {y : E | y.1=i}.indicator (fun _ => d i)
  have hi i (_ : i ∈ Finset.univ) : Integrable (F i) ((P) t x) :=
    (integrable_const _).indicator (hm _)
  have he (i) : prob C G b m x t i * flow C G J (i,b.step t x.2.1,0) = ∫ y, F i y ∂(P) t x := by
    unfold F
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul];rfl
  simp_rw [he]
  rw [← integral_finset_sum _ hi]
  refine integral_congr_ae ?_
  filter_upwards [background C G b m 0 x ht] with y hy
  rw [Finset.sum_eq_single y.1]
  · have hh : y.2.2 = 0 := Subsingleton.elim _ _
    simp only [F,Set.indicator_of_mem (show y ∈ {z : E | z.1=y.1} from rfl),d,← hy,← hh]
  · intro j _ hj
    simp [F,hj.symm]
  simp

theorem material {t : ℝ} (ht : 0 ≤ t) (j : I) :
    HasDerivWithinAt (fun u => prob C G b m x u j)
      (∑ i, prob C G b m x t i * flow C G {j} (i,b.step t x.2.1,0)) (Ici 0) t := by
  let F (s) := ∫ y, flow C G {j} y ∂(P) s x
  have hc : Continuous F := by
    have h := Complex.continuous_re.comp (time C G b m 0 x
      (Complex.continuous_ofReal.comp (flow_cont C G {j})) (flow_bound C G {j}))
    simpa only [mean,Function.comp_def,integral_complex_ofReal,Complex.ofReal_re] using h
  have hd : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [← reduction C G b m x t ht]
  have hh (u) (hu : 0 ≤ u) : prob C G b m x u j =
      flag {j} x.1 + ∫ s in (0:ℝ)..u,F s := by
    rw [intervalIntegral.integral_of_le hu]
    exact balance C G b m 0 x {j} hu
  exact (hd.const_add _).hasDerivWithinAt.congr (fun u hu => hh u hu) (hh t ht)


end Reaction

end RenewableSelfRevision.HistoricalFieldForward
