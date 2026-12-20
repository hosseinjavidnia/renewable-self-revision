import RenewableSelfRevision.HistoricalFieldClosure.Gates

/-! Any finite set of prescribed progression, cycle and absorbing phases.
Only the phase and its intensity change at a material event. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

structure Channels (I : Type*) where
  go : I → I
  loss : I → I
  k : I → ℝ
  ω : I → ℝ
  hk : ∀ i, 0 ≤ k i
  hw : ∀ i, 0 ≤ ω i

namespace Channels
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ)))

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem h_cont : Continuous (fun z : State I X ι => C.k z.1 * G.read z.2) :=
  ((show Continuous C.k from continuous_of_discreteTopology).comp continuous_fst).mul
    (G.hc.comp continuous_snd)

def marks : Marks (State I X ι) where
  progress z := (C.go z.1,z.2)
  death z := (C.loss z.1,z.2)
  h z := C.k z.1 * G.read z.2
  d z := C.ω z.1
  B := ∑ i, C.k i * G.B + ∑ i, C.ω i
  hp := ((show Continuous C.go from continuous_of_discreteTopology).measurable.comp
    measurable_fst).prodMk measurable_snd
  hd := ((show Continuous C.loss from continuous_of_discreteTopology).measurable.comp
    measurable_fst).prodMk measurable_snd
  hm := (C.h_cont G).measurable
  dm := (show Continuous C.ω from continuous_of_discreteTopology).measurable.comp measurable_fst
  pos z := mul_nonneg (C.hk _) (G.bounds z.2).1
  nonneg z := C.hw _
  bound z := by
    have hb := (G.bounds z.2).1.trans (G.bounds z.2).2
    exact add_le_add ((mul_le_mul_of_nonneg_left (G.bounds z.2).2 (C.hk z.1)).trans
      (Finset.single_le_sum (f:=fun i => C.k i * G.B)
        (fun i _ => mul_nonneg (C.hk i) hb) (Finset.mem_univ _)))
      (Finset.single_le_sum (f:=C.ω) (fun i _ => C.hw i) (Finset.mem_univ _))

theorem rate_cont : Continuous (C.marks G).rate :=
  (C.h_cont G).add ((show Continuous C.ω from continuous_of_discreteTopology).comp continuous_fst)

def kernel (b : Background X) (m : ι → Mode) (c : I → ι → ℝ) :=
  Field.transition b m c (C.marks G) (C.rate_cont G)

instance stochastic (b : Background X) (m : ι → Mode) (c : I → ι → ℝ) (t : ℝ) :
    IsMarkovKernel (C.kernel G b m c t) :=
  (Field.process b m c (C.marks G) (C.rate_cont G)).prob_P _ _

theorem initial (b : Background X) (m : ι → Mode) (c : I → ι → ℝ) (x : State I X ι) :
    C.kernel G b m c 0 x = Measure.dirac x := Field.zero _ _ _ _ _ _

theorem compose (b : Background X) (m : ι → Mode) (c : I → ι → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C.kernel G b m c (t+s) = C.kernel G b m c t ∘ₖ C.kernel G b m c s :=
  Field.composition b m c (C.marks G) (C.rate_cont G) hs ht

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
