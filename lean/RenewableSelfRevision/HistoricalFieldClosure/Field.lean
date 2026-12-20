import RenewableSelfRevision.HistoricalFieldClosure.Background

/-! A common switching law for a heat background, finitely many OU modes and
material marks. Uptake changes the mode drifts as a function of the current phase. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

abbrev State (I X ι : Type*) := I × X × (ι → ℝ)
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

namespace Field
variable (b : Background X) (m : ι → Mode) (c : I → ι → ℝ)

def move (w : ι → Path) (s t : ℝ) (x : State I X ι) : State I X ι :=
  (x.1,b.step (t-s) x.2.1,fun i => Noise.move (m i) (c x.1 i) (w i) s t (x.2.2 i))

omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I]
    [Fintype I] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem start (w : ι → Path) (s : ℝ) (x : State I X ι) :
    move b m c w s s x = x := by simp [move,b.zero,Noise.move_start]

omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I]
    [Fintype I] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem restart (w : ι → Path) (s u t : ℝ) (x : State I X ι)
    (hs : s ≤ u) (ht : u ≤ t) :
    move b m c w u t (move b m c w s u x) = move b m c w s t x := by
  simp [move,b.law _ _ (sub_nonneg.mpr ht) (sub_nonneg.mpr hs),
    show t-u+(u-s)=t-s by ring,Noise.move_restart]

theorem scalar_cont {Y : Type*} [TopologicalSpace Y] (a : Mode)
    {k : Y → ℝ} {w : Y → Path} {s t x : Y → ℝ} (hk : Continuous k) (hw : Continuous w)
    (hs : Continuous s) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun z => Noise.move a (k z) (w z) (s z) (t z) (x z)) :=
  by unfold Noise.move Noise.term; fun_prop

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem cont :
    Continuous (fun z : Lift (ι → Path) (State I X ι) × ℝ =>
      move b m c z.1.1.2 z.1.1.1 z.2 z.1.2) := by
  have hc : Continuous c := continuous_of_discreteTopology
  unfold move
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ ?_)
  · exact b.joint.comp (show Continuous (fun z : Lift (ι → Path) (State I X ι) × ℝ =>
      (z.2-z.1.1.1,z.1.2.2.1)) by fun_prop)
  refine continuous_pi fun i => ?_
  apply scalar_cont (m i)
  all_goals fun_prop

variable (M : Marks (State I X ι)) (hm : Continuous M.rate)

def process : Switch (ι → Path) (State I X ι) where
  move := move b m c
  jump := M.mark
  rate := M.rate
  B := M.B
  motion := (cont b m c).measurable
  hr := M.rate_meas
  start := start b m c
  restart := restart b m c
  hc w s x := hm.comp ((cont b m c).comp
    (show Continuous (fun t : ℝ => (((s,w),x),t)) by fun_prop))
  bound x := ⟨M.rate_nonneg x,M.bound x⟩
  prob := inferInstance

def glue (s : ℝ≥0) : (process b m c M hm).Splice (Noise.law ι) s where
  combine := Noise.glue m s
  law := Noise.glue_law m s
  past w v a u x _ hu ht := by
    change move b m c _ (a+0) (u+0) x = move b m c w a u x
    simp only [add_zero,move,Noise.glue,Noise.move_past _ s _ _ _ _ (hu.trans ht) ht]
  future w v t a u x ha hu _ := by
    change move b m c _ (a+s) (u+s) x = move b m c v a u x
    simp only [move,add_sub_add_right_eq_sub,Noise.glue,
      Noise.move_future _ s _ _ _ _ ha (ha.trans hu)]

def transition (t : ℝ) := (process b m c M hm).P (Noise.law ι) t

theorem zero (x : State I X ι) : transition b m c M hm 0 x = Measure.dirac x :=
  (process b m c M hm).averaged_zero _ _

theorem composition {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transition b m c M hm (t+s) = transition b m c M hm t ∘ₖ transition b m c M hm s :=
  (process b m c M hm).physical _ hs ht (glue b m c M hm ⟨s,hs⟩)

end Field
end RenewableSelfRevision.HistoricalFieldClosure
