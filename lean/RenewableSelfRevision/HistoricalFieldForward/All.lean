import RenewableSelfRevision.HistoricalFieldForward.SharedLaw

/-! Paid event counts transfer on the successful branch through
a countably measurable path event. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Renew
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

open Recorder


omit [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [Fintype ι] in
theorem right (z : Future.Ω E) {τ : Future.Ω E → ℝ} (ht : 0 ≤ τ z) (t : ℝ) (_hu : 0 ≤ t) :
    ContinuousWithinAt (fun u : ℝ => (Future.path τ z u.toNNReal).1) (Ici t) t := by
  let g (u : ℝ) := τ z + (u.toNNReal:ℝ)
  have he : Continuous g := by unfold g;fun_prop
  have hh : MapsTo g (Ici t) (Ici (g t)) :=
    fun u hu => add_le_add_left (show (t.toNNReal:ℝ) ≤ u.toNNReal from
      NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hu)) _
  have hv : 0 ≤ g t := add_nonneg ht t.toNNReal.coe_nonneg
  exact ((Sample.right z (g t) hv).comp he.continuousWithinAt hh).fst

theorem renewal (x : E) {B D : Set E} (hb : IsClopen B) (hd : IsClopen D)
    {a : ℝ} (ha : 0 < a) {j k : Fin 6}
    (h : ∀ y ∈ B, ∀ᵐ z ∂μ y,
      Tendsto (fun t => Pay.labels j k (visits z t) / t) atTop (𝓝 a)) :
    ∀ᵐ z ∂(μ x).restrict (Hit.success B D), ∀ i l : Fin 6,
      Tendsto (fun t => Pay.labels i l (count (Future.path (Hit.τ B) z) t) / t)
        atTop (𝓝 a) := by
  have hp (y : E) (hy : y ∈ B) : ∀ᵐ z ∂μ y, Future.path 0 z ∈ event a := by
    filter_upwards [h y hy] with z hz
    simp only [event,mem_setOf_eq,at_zero]
    exact (inverse hz).comp tendsto_natCast_atTop_atTop
  filter_upwards [Construction.after_formation C G b m c x hb hd (measurable a) hp] with z hz
  exact paid ha hz (right z (Hit.nonneg B z))


open Identify Cycle
omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I]
    [Fintype I] in
theorem relabel {j : Fin 6 → I} (hj : Function.Injective j) (p : ℝ → Fin 6) :
    Counter.count (fun t => j (p t)) = Counter.count p := by
  classical
  have he (n q) : Counter.chain (fun t => j (p t)) n q ↔ Counter.chain p n q := by
    induction n generalizing q with
    | zero => simp [Counter.chain]
    | succ n ih => simp only [Counter.chain,ih,ne_eq,hj.eq_iff]
  simp only [Counter.count,he]

theorem launch (x : E) {B D : Set E} (hb : IsClopen B) (hd : IsClopen D)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {j : Fin 6 → I} (hj : Function.Injective j)
    (hk : ∀ i, C.k (j i) = r) (hw : ∀ i, C.ω (j i) = 0)
    (hg : ∀ i, C.go (j i) = j (i+1)) (hl : ∀ i, C.loss (j i) = j i)
    (he : ∀ y ∈ B, ∃ i, j i = y.1)
    (hs : ∀ y ∈ B, ∀ i, j i = y.1 →
      ∀ᵐ z ∂Construction.law (channels hr) G b m (c ∘ j) (i,y.2),
        Tendsto (fun t => Pay.labels 0 1 (visits z t) / t) atTop (𝓝 a)) :
    ∀ᵐ z ∂(μ x).restrict (Hit.success B D), ∀ i l : Fin 6,
      Tendsto (fun t => Pay.labels i l (count (Future.path (Hit.τ B) z) t) / t)
        atTop (𝓝 a) := by
  have hp (y : E) (hy : y ∈ B) : ∀ᵐ z ∂μ y, Future.path 0 z ∈ event a := by
    obtain ⟨i,hi⟩ := he y hy
    let V := Construction.sys (channels hr) G b m (c ∘ j)
    let e := place (X:=X) (ι:=ι) j
    have hu := path_law V (Construction.sys C G b m c) e (place_cont j)
      (embedded C G b m c hr j hk hw hg hl) (Noise.law ι)
      (Construction.join (channels hr) G b m (c ∘ j)) (Construction.join C G b m c) (i,y.2)
    rw [show e (i,y.2) = y from by simp [e,place,hi]] at hu
    have hm : Measurable (fun z => e ∘ Future.path 0 z) :=
      measurable_pi_iff.mpr fun _ => (place_cont j).measurable.comp
        ((measurable_pi_apply _).comp (Future.path_meas measurable_const))
    have h₀ : Measurable (Future.path (0 : Future.Ω E → ℝ)) := Future.path_meas measurable_const
    refine (ae_map_iff h₀.aemeasurable (p:=fun p => p ∈ event a) (measurable a)).mp ?_
    unfold Construction.law
    rw [hu]
    refine (ae_map_iff hm.aemeasurable (p:=fun p => p ∈ event a) (measurable a)).mpr ?_
    filter_upwards [hs y hy i hi] with z hz
    have ht (t : ℝ) : count (e ∘ Future.path 0 z) t = visits z t := by
      exact (relabel hj (Counter.seen (fun u : ℝ => (Future.path 0 z u.toNNReal).1) t)).trans
        (at_zero z t)
    simp only [event,mem_setOf_eq,ht]
    exact (inverse hz).comp tendsto_natCast_atTop_atTop
  filter_upwards [Construction.after_formation C G b m c x hb hd (measurable a) hp] with z hz
  exact paid ha hz (right z (Hit.nonneg B z))

end Renew

end RenewableSelfRevision.HistoricalFieldForward
