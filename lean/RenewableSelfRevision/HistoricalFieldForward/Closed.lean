import RenewableSelfRevision.HistoricalFieldForward.Balance

/-! A closed material class cannot be left after its first hit.
The proof also permits an absorbing dispersal label. -/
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

open HistoricalFieldPaths
open HistoricalFieldClosure.Stopping
variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
local notation "μ" => Construction.law C G b m c

variable {J : Set I} (hj : ∀ y, 0 ≤ flow C G J y)
include hj

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem stays (x : E) (hx : x.1 ∈ J) {t : ℝ} (ht : 0 ≤ t) :
    C.kernel G b m c t x {y | y.1 ∉ J} = 0 := by
  let A := {y : E | y.1 ∈ J}
  have ha : MeasurableSet A := measurable_fst (Set.toFinite J).measurableSet
  have he : (C.kernel G b m c t x).real A = 1 := by
    refine le_antisymm measureReal_le_one ?_
    unfold A
    rw [balance C G b m c x J ht,flag,indicator_of_mem hx]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => integral_nonneg hj))
  have hm := congrArg ENNReal.ofReal he
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] at hm
  change C.kernel G b m c t x Aᶜ = 0
  rw [measure_compl ha (measure_ne_top _ _),hm,measure_univ,tsub_self]

theorem pair (x : E) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ z ∂μ x, (Sample.X z s).1 ∈ J → (Sample.X z t).1 ∈ J := by
  let B := {y : E | y.1 ∈ J}
  let A := {z : Future.Ω E | Sample.X z s ∈ B}
  have hb : MeasurableSet B := measurable_fst (Set.toFinite J).measurableSet
  have ha : MeasurableSet A := Sample.at_time s hb
  have h : AtTime (Sample.filtration E) (fun _ => s) A := by
    intro u hu
    by_cases h : s ≤ u
    · simpa [h] using (Sample.filtration E).mono h _ (Sample.adapted s hs hb)
    simp [h]
  have h₀ := Construction.restart C G b m c x (t-s) (sub_nonneg.mpr ht)
    measurable_const (fun _ => hs) h
  simp only [add_sub_cancel] at h₀
  have hm : Measurable (fun z => C.kernel G b m c (t-s) (Sample.X z s)) :=
    (C.kernel G b m c (t-s)).measurable.comp (Sample.at_time _)
  have he : ((μ x).restrict A).map (fun z => Sample.X z t) Bᶜ = 0 := by
    rw [h₀,Measure.bind_apply hb.compl hm.aemeasurable]
    refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero_fun
    filter_upwards [ae_restrict_mem ha] with z hz
    exact stays C G b m c hj _ hz (sub_nonneg.mpr ht)
  rw [Measure.map_apply (Sample.at_time _) hb.compl,Measure.restrict_apply' ha] at he
  rw [ae_iff]
  exact measure_mono_null (fun z hz => by
    have e := Classical.not_imp.mp hz
    exact ⟨e.2,e.1⟩) he

theorem reached (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂μ x, z ∈ Hit.byTime {y : E | y.1 ∈ J} t ↔ (Sample.X z t).1 ∈ J := by
  have hh (n k) : ∀ᵐ z ∂μ x, atGrid n k ≤ t →
      (Sample.X z (atGrid n k)).1 ∈ J → (Sample.X z t).1 ∈ J := by
    by_cases h : atGrid n k ≤ t
    · exact (pair C G b m c hj x (by unfold atGrid;positivity) h).mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))] with z hz
  refine ⟨fun h => ?_,fun h => Hit.known _ ht le_rfl h⟩
  rcases Hit.witness _ (Construction.clopen J) h with h|⟨n,k,h,h'⟩
  · exact h
  exact hz n k h h'

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
