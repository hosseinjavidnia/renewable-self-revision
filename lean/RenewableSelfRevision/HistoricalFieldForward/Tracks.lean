import RenewableSelfRevision.HistoricalFieldForward.Record

/-! Compatibility of counted jumps and integrated rate with the scaled law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
open HistoricalFieldPaths
namespace Recorder

local instance tape_singleton {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] : MeasurableSingletonClass (Tape Y) where
  measurableSet_singleton y := by
    have e : ({y} : Set (Tape Y)) = ⋂ q : ℚ, {z : Tape Y | z.1 q = y.1 q} := by
      ext z
      simp only [mem_singleton_iff,mem_iInter,mem_setOf_eq]
      refine ⟨fun h q => by rw [h],fun h => ?_⟩
      apply Subtype.ext
      funext t
      have hh := (z.2 t).tendsto.prodMk_nhds (y.2 t).tendsto
      refine isClosed_diagonal.mem_of_frequently_of_tendsto ?_ hh
      intro hn
      obtain ⟨u,hu,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < u from hu)
      exact hs (show (q:ℝ) ∈ Ico t u from ⟨hq.le,hq'⟩) (h q)
    rw [e]
    exact MeasurableSet.iInter fun q => Tape.eval (q:ℝ) (measurableSet_singleton _)
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
open HistoricalFieldPaths
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (HistoricalFieldPaths.Memory (State I X ι))
local notation "M" => C.marks G
local notation "S" => Construction.sys C G b m c
local notation "L" => Switch.run (HistoricalFieldPaths.System.recorded (Construction.sys C G b m c))
variable (hne : ∀ i, C.go i ≠ i)
    (hd : ∀ i, C.ω i = 0)

include hd in
theorem marked (z : H) (hpos : 0 < (L).rate z) : (L).mark z = Measure.dirac (update C z) := by
  let R := (S).recorded
  let y := z.2
  have he : (M).ratio y.1.2 = 1 := by
    have h : (M).d y.1.2 = 0 := hd _
    change 0 < (M).h y.1.2 + (M).d y.1.2 at hpos
    rw [h,add_zero] at hpos
    rw [Marks.ratio,Marks.rate,h,add_zero,div_self hpos.ne']
  have hu {f : H → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ v, f v ∂(L).mark z) = f (update C z) := by
    refine Eq.trans (R.mark_test z.1.2 z.1.1 y hf) ?_
    have hm : Measurable (fun x => f (z.1,x)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    refine Eq.trans ((S).jump_test y hm) ?_
    have hi : Measurable (fun a => f (z.1,(y.1.1,a),y.2)) :=
      hm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    refine Eq.trans ((M).mark_test y.1.2 hi) ?_
    rw [he,sub_self,ENNReal.ofReal_one,ENNReal.ofReal_zero,zero_mul,add_zero,one_mul]
    rfl
  ext B hB
  have hf : Measurable (B.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hB
  simpa only [lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply_univ,
    Measure.dirac_apply' _ hB] using hu hf

include hd hne in
theorem tracks [T2Space X] :
    Tilt.Tracks L ok N (A C G b m c) := by
  refine ⟨fun x _ hx ht => moving C G b m c x hx ht,?_,?_,?_⟩
  · intro x t hx ht
    exact congrArg Counter.count (unchanged C G b m c x hx ht)
  · intro x t hx ht
    exact Charge.add S (C.rate_cont G) x.2 x.1.2 hx.1 hx.2.1 ht
  intro x t hx ht hpos
  rw [marked C G b m c hd _ hpos]
  have h := jump C G b m c hne x hx ht
  haveI : MeasurableSingletonClass (Tape E) := tape_singleton
  haveI : MeasurableSingletonClass (Memory E) := by unfold Memory; infer_instance
  haveI : MeasurableSingletonClass (ι → Path) := inferInstance
  haveI : MeasurableSingletonClass H := by unfold Lift; infer_instance
  have hh : ∀ᵐ y ∂Measure.dirac (update C ((L).advance x t)), y = update C ((L).advance x t) :=
    (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  filter_upwards [hh] with y hy
  rw [hy]
  exact ⟨h.1,h.2,Charge.same S _ _⟩

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
