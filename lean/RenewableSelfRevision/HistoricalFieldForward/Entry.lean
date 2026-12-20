import RenewableSelfRevision.HistoricalFieldForward.Subdensity

/-! S12.146 and W05 last-installation formula with the actual subdensity.
For W05 the reference background is constant and c may vary with the phase. -/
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

theorem background (x : E) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ y ∂C.kernel G b m c s x, y.2.1 = b.step s x.2.1 := by
  have he := Stopping.marginal (Construction.realization C G b m c x)
    (Construction.initial C G b m c x) hs
  rw [← he]
  exact (ae_map_iff (Sample.at_time _).aemeasurable
    (((measurable_fst.comp measurable_snd).prodMk measurable_const)
      isClosed_diagonal.measurableSet)).mpr (Construction.background C G b m c x hs)

def fieldFlux (i : I) (x : E) (s : ℝ) :=
  ∫ z, (q C G b m c x i s z).toReal * (C.k i * G.read (b.step s x.2.1,z))

theorem density_flux (i : I) (x : E) {s : ℝ} (hs : 0 < s) :
    (∫ y in {y : E | y.1 = i}, C.k y.1 * G.read y.2 ∂C.kernel G b m c s x) =
      fieldFlux C G b m c i x s := by
  let f (z : ι → ℝ) := C.k i * G.read (b.step s x.2.1,z)
  have hf : Measurable f := measurable_const.mul
    (G.hc.measurable.comp (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ (real_density C G b m c x i hs hf)
  have hi : MeasurableSet {y : E | y.1=i} := measurable_fst (measurableSet_singleton i)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (background C G b m c x hs.le),
    ae_restrict_mem hi] with y hy hy'
  rw [show y.1 = i from hy',← hy]

theorem entry {J D : Set I} (hd : ∀ y, 0 ≤ flow C G D y) (hj : Disjoint J D)
    {i : I} (hg : ∀ j, flag J (C.go j) - flag J j = flag {i} j)
    (hl : ∀ j, C.ω j * (flag J (C.loss j)-flag J j) = 0)
    (x : E) (hx : x.1 ∉ J) {t : ℝ} (ht : 0 ≤ t) :
    let B := {z : E | z.1 ∈ J}
    let A := {z : E | z.1 ∈ D}
    (μ x).real (Hit.success B A ∩ {z | Hit.τ B z ≤ t}) =
      ∫ s in Ioc 0 t, fieldFlux C G b m c i x s := by
  refine (flux C G b m c hd hj hg hl x hx ht).trans ?_
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
    density_flux C G b m c i x hs.1)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
