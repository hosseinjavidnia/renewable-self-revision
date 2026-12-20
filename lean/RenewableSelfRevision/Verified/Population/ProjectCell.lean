import RenewableSelfRevision.Verified.Population.Observed
import RenewableSelfRevision.Verified.Parent.ParentLifetime

noncomputable section
namespace Population.Projection
open ProbabilityTheory MeasureTheory Filter Set Topology
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

def piece (a : Rates) (s : State) (i : Channel) := {x : Draw | pick a s x.2 = some i}
theorem meas (a : Rates) (s : State) (i : Channel) :
    MeasurableSet (piece a s i) := measurable_snd (fiber _ _ _)

theorem cuts (a : Rates) (s : State) :
    (active s : Set Channel).PairwiseDisjoint (piece a s) := by
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h (Option.some.inj (Eq.trans (Eq.symm hi) hj))

theorem all (a : Rates) (s : State) : ∀ᵐ w ∂law, root w ∈ ⋃ i ∈ active s,piece a s i := by
  filter_upwards [Population.regular a s] with w hw
  obtain ⟨i,hi⟩ := (hw []).2
  exact mem_iUnion₂.mpr ⟨i,(selected _ _ hi).1,hi⟩

theorem fst_sub : MeasurePreserving (fun w => (root w,sub false w)) law (draw.prod law) := by
  have hh : IndepFun root (sub false) law := Population.parent.comp measurable_id measurable_fst
  have hr : law.map root = draw := (at_node []).map_eq
  refine ⟨root_meas.prodMk (sub_meas false),?_⟩
  rw [←hr]
  exact ((indepFun_iff_map_prod_eq_prod_map_map root_meas.aemeasurable
    (sub_meas false).aemeasurable).mp hh).trans (by rw [(child false).map_eq])

theorem equal_cell (a : Rates) (s : State) (i : Channel) (hi : i ∈ active s) :
    (draw.restrict (piece a s i)).map (fun x => clock x / rate a s) =
      ((row a.rates).restrict (win (active s) i)).map (fun w => w i) := by
  ext B hB
  have hm : Measurable (fun x => clock x / rate a s) := by fun_prop
  rw [Measure.map_apply hm hB,Measure.map_apply (measurable_pi_apply i) hB,
      Measure.restrict_apply (hm hB),Measure.restrict_apply (measurable_pi_apply i hB),
      inter_comm _ (piece a s i),inter_comm _ (win (active s) i)]
  exact fresh_jump a s hi hB

theorem term {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {A : Set X} (ha : MeasurableSet A) (f : X → Y → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ z in Prod.fst ⁻¹' A, Function.uncurry f z ∂μ.prod ν) =
    ∫⁻ x in A, ∫⁻ y, f x y ∂ν ∂μ := by
  rw [←lintegral_indicator (measurable_fst ha)]
  rw [lintegral_prod _ (hf.indicator (measurable_fst ha)).aemeasurable,
      ←lintegral_indicator ha]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · simp [Set.indicator,hx]
  · simp [Set.indicator,hx]

theorem on_cut {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {P : Measure Z} [IsProbabilityMeasure ν]
    {x : Z → X} {y : Z → Y} (h : MeasurePreserving (fun w => (x w,y w)) P (μ.prod ν))
    {A : Set X} (ha : MeasurableSet A) {t : X → ℝ} (ht : Measurable t)
    (g : ℝ → Y → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ w in x ⁻¹' A, g (t (x w)) (y w) ∂P) =
    ∫⁻ r, ∫⁻ u, g r u ∂ν ∂(μ.restrict A).map t := by
  have hf : Measurable (Function.uncurry (fun a z => g (t a) z)) :=
    hg.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have he := setLIntegral_map (μ:=P) (measurable_fst (β:=Y) ha) hf h.measurable
  rw [h.map_eq,term ha _ hf] at he
  rw [lintegral_map (Measurable.lintegral_prod_right hg) ht]
  exact he.symm

end Population.Projection
