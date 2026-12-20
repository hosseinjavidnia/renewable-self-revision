import RenewableSelfRevision.HistoricalFieldPaths.Physical

/-! The reference evolution is deterministic simultaneously at every time,
including the random entrance time. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Construction
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem preserve (z : Lift (ι → Path) (State I X ι)) :
    ∀ᵐ y ∂(C.law G b m c).run.mark z, y.1 = z.1 ∧ y.2.2.1 = z.2.2.1 := by
  change ∀ᵐ y ∂(Kernel.id ∥ₖ (C.marks G).mark) z, _
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod]
  have hm : Measurable (Prod.mk z.1 : State I X ι → Lift (ι → Path) (State I X ι)) :=
    measurable_const.prodMk measurable_id
  have he : MeasurableSet {y : Lift (ι → Path) (State I X ι) |
      y.1 = z.1 ∧ y.2.2.1 = z.2.2.1} := (measurableSet_eq_fun
        measurable_fst measurable_const).inter
          (((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            measurable_const) isClosed_diagonal.measurableSet)
  apply (ae_map_iff hm.aemeasurable he).mpr
  exact (C.marks G).mark_ae z.2 (hm he) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem background (x : State I X ι) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂law C G b m c x, (Sample.X z t).2.1 = b.step t x.2.1 := by
  let L := (C.law G b m c).run
  let Q (z : Lift (ι → Path) (State I X ι)) := 0 ≤ z.1.1 ∧ z.2.2.1 = b.step z.1.1 x.2.1
  have hf (z u) (h : Q z) (hu : L.now z ≤ u) : Q (L.advance z u) := by
    refine ⟨h.1.trans hu,?_⟩
    change b.step (u-z.1.1) z.2.2.1 = b.step u x.2.1
    rw [h.2,b.law _ _ (sub_nonneg.mpr (show z.1.1 ≤ u from hu)) h.1,sub_add_cancel]
  have hj (z) (h : Q z) : ∀ᵐ y ∂L.mark z, Q y := by
    filter_upwards [preserve C G b m c z] with y hy
    simpa only [Q,hy.1,hy.2] using h
  let A := {y : State I X ι | y.2.1 ≠ b.step t x.2.1}
  have ha : MeasurableSet A := (((measurable_fst.comp measurable_snd).prodMk
    measurable_const) isClosed_diagonal.measurableSet).compl
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable f := measurable_const.indicator ha
  have hh : Measurable (fun z : Lift (ι → Path) (State I X ι) => f z.2) := hm.comp measurable_snd
  have he := Stopping.marginal (realization C G b m c x) (initial C G b m c x) ht
  rw [ae_iff]
  change law C G b m c x ((fun z => Sample.X z t) ⁻¹' A) = 0
  rw [← Measure.map_apply (Sample.at_time _) ha,he]
  have e : (∫⁻ y, f y ∂C.kernel G b m c t x) ≤ 0 := by
    refine Eq.trans_le ((C.law G b m c).P_test (Noise.law ι) t x hm) ?_
    have hz : (∫⁻ _ : ι → Path, (0:ℝ≥0∞) ∂Noise.law ι) = 0 := lintegral_zero_fun
    refine le_trans (lintegral_mono fun w => ?_) hz.le
    refine Eq.trans_le ((C.law G b m c).conditional_test t w x hm) ?_
    have hs : Q ((0,w),x) := ⟨le_rfl,(b.zero _).symm⟩
    refine le_trans (L.invariant Q hf hj ((0,w),x) t hs ht hh
      (measurable_const (a:=(0:ℝ≥0∞))) ?_) lintegral_zero_fun.le
    intro y hy hy'
    have h : y.2 ∉ A := fun hn => hn (hy.2.trans (by rw [show y.1.1 = t from hy']))
    simp [f,h]
  simpa only [f,lintegral_indicator ha,lintegral_const,one_mul,Measure.restrict_apply_univ]
    using le_zero_iff.mp e

theorem autonomous (x : State I X ι) :
    ∀ᵐ z ∂law C G b m c x, ∀ t, 0 ≤ t → (Sample.X z t).2.1 = b.step t x.2.1 := by
  open Stopping in
    have hh (n k) := background C G b m c x (t:=atGrid n k) (by unfold atGrid;positivity)
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))] with z hz
    intro t ht
    have he : Tendsto (fun n => upper n t) atTop (𝓝[≥] t) := by simpa using upper_right ht 0
    have h1 := (Sample.right z t ht).tendsto.comp he
    have h2 := b.joint.continuousAt.tendsto.comp
      ((tendsto_nhdsWithin_iff.mp he).1.prodMk_nhds (tendsto_const_nhds (x:=x.2.1)))
    exact tendsto_nhds_unique (((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp h1).congr
      (fun n => hz n (index n t))) h2

end Construction

end RenewableSelfRevision.HistoricalFieldPaths
