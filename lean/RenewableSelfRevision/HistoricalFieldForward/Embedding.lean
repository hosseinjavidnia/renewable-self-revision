import RenewableSelfRevision.HistoricalFieldForward.Identify
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Identify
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

open Cycle
variable {r : ℝ} (hr : 0 < r) (j : Fin 6 → I)

def place (x : State (Fin 6) X ι) : E := (j x.1,x.2)

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] in
omit [DiscreteTopology I] in
theorem place_cont : Continuous (place (X:=X) (ι:=ι) j) :=
  ((show Continuous j from continuous_of_discreteTopology).comp continuous_fst).prodMk continuous_snd

theorem embedded (hk : ∀ i, C.k (j i) = r) (hd : ∀ i, C.ω (j i) = 0)
    (hg : ∀ i, C.go (j i) = j (i+1)) (hl : ∀ i, C.loss (j i) = j i) :
    Shares ((channels hr).law G b m (c ∘ j)) S (place j) := by
  have he := (place_cont (X:=X) (ι:=ι) j).measurable
  refine ⟨he,fun _ _ _ _ => rfl,?_,?_⟩
  · intro y
    change C.k (j y.1) * G.read y.2 + C.ω (j y.1) = r * G.read y.2 + 0
    rw [hk,hd]
  intro y f hf
  let R := (channels hr).marks G
  have hh : Measurable (fun z => f (place j z)) := hf.comp he
  change (∫⁻ z, f z ∂(M).mark (place j y)) = ∫⁻ z, f (place j z) ∂R.mark y
  rw [Marks.mark_test _ _ hf,Marks.mark_test _ _ hh]
  simp only [Marks.ratio,Marks.rate,Channels.marks,channels,place,R,hk,hd,hg,hl,id_eq]

end Identify

end RenewableSelfRevision.HistoricalFieldForward
