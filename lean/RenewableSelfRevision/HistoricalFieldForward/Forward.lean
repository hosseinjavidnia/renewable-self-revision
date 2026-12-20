import RenewableSelfRevision.HistoricalFieldForward.Fourier

/-! Joint Fourier forward system of the actual transition law. Choosing p
as a precursor indicator isolates the corresponding killed sublaw. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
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

open Wave
variable (p : I → ℂ) (ξ : ι → ℝ)

theorem energy (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Integrable V (C.kernel G b m c t x) := by
  by_cases hn : Nonempty ι
  · obtain ⟨j,hj⟩ := Finite.exists_min (fun i => (m i).a)
    obtain ⟨B,hB⟩ := Finite.exists_le (fun i => ∑ j, c i j ^ 2)
    have h₀ (i) : ∑ j, c i j ^ 2 ≤ (|B|+1)^2 :=
      (hB i).trans (by nlinarith [le_abs_self B,abs_nonneg B])
    exact (C.drift G b m c (m j).ha hj (by positivity) h₀ x ht).1
  letI := not_nonempty_iff.mp hn
  have hv : (V : E → ℝ) = fun _ => 0 := by ext; simp [V]
  rw [hv]
  exact integrable_const _

theorem integrable_bound (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (boundF m c ξ) (C.kernel G b m c t x) := by
  let ν := C.kernel G b m c t x
  have he := energy C G b m c x ht
  have hy (j : ι) : Integrable (fun y : E => y.2.2 j) ν := by
    refine (he.add (integrable_const 1)).mono'
      (show Measurable (fun y : E => y.2.2 j) by fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h : y.2.2 j ^ 2 ≤ V y := Finset.single_le_sum (f:=fun i => y.2.2 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    change ‖y.2.2 j‖ ≤ V y+1
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (y.2.2 j),sq_nonneg (|y.2.2 j|-1)]
  have hc (j : ι) : Integrable (fun y : E => c y.1 j / (m j).a) ν := by
    obtain ⟨B,hB⟩ := Finite.exists_le (fun i => ‖c i j / (m j).a‖)
    exact Integrable.of_bound ((show Continuous (fun i => c i j / (m j).a)
      from continuous_of_discreteTopology).measurable.comp measurable_fst).aestronglyMeasurable
      B (Eventually.of_forall fun _ => hB _)
  have hi (j : ι) :
      Integrable (fun y : E => coeff (m j) (c y.1 j) (y.2.2 j) (ξ j)) ν :=
    (((hy j).add (hc j)).abs.const_mul _).add (integrable_const _)
  exact (integrable_finset_sum Finset.univ (fun j _ => hi j)).const_mul 2

def forward (y : E) := source C G (mode p ξ) y + mode p ξ y * gen m c ξ y

theorem equation (hp : ∀ i, ‖p i‖ ≤ 1) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun v => mean C G b m c (mode p ξ) v x)
      (mean C G b m c (forward C G m c p ξ) t x) (Ici t) t :=
  generator C G b m c x ht (mode_test p ξ hp) (mode_cont p ξ)
    (limit_free C G b m c p ξ) (integrable_bound C G b m c ξ x ht)
    (fun _ hu => speed C G b m c p ξ hp hu)

theorem initial (hp : ∀ i, ‖p i‖ ≤ 1) (x : E) :
    Tendsto (fun v => mean C G b m c (mode p ξ) v x) (𝓝[≥] 0) (𝓝 (mode p ξ x)) := by
  have he := (equation C G b m c p ξ hp x (t:=0) le_rfl).continuousWithinAt.tendsto
  have h₀ : mean C G b m c (mode p ξ) 0 x = mode p ξ x := by
    rw [mean,C.initial,integral_dirac' _ _ (mode_test p ξ hp).1.stronglyMeasurable]
  rwa [h₀] at he

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
