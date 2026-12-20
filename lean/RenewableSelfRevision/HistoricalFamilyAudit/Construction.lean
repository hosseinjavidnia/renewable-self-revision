import RenewableSelfRevision.HistoricalFamilyAudit.Thinning

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {a b s : ℝ} {B R C : Set Ω}

omit [MeasurableSpace Ω] in
theorem cells (B R C : Set Ω) :
    {w | kind B R C w=0}=Bᶜ ∧
    {w | kind B R C w=1}=(B \ R) \ ((B \ R) ∩ C) ∧
    {w | kind B R C w=2}=(B \ R) ∩ C ∧
    {w | kind B R C w=3}=(B ∩ R) \ ((B ∩ R) ∩ C) ∧
    {w | kind B R C w=4}=(B ∩ R) ∩ C := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ext w <;> by_cases hb : w ∈ B <;> by_cases hr : w ∈ R <;>
    by_cases hc : w ∈ C <;> simp +decide [kind,hb,hr,hc]

theorem masses (hB : MeasurableSet B) (hR : MeasurableSet R) (hC : MeasurableSet C)
    (bud : μ.real B=a) (fuel : μ.real (B ∩ R) = μ.real B*b)
    (stop : μ.real ((B \ R) ∩ C) = μ.real (B \ R)*s)
    (again : μ.real ((B ∩ R) ∩ C) = μ.real (B ∩ R)*s)
    (i : Fin 5) : μ.real {w | kind B R C w=i} = weight a b s i := by
  obtain ⟨c0,c1,c2,c3,c4⟩ := cells B R C
  have hd : μ.real (B \ R)=a*(1-b) := by
    rw [show B \ R=B \ (B ∩ R) by ext; simp,measureReal_diff
      Set.inter_subset_left (hB.inter hR),fuel,bud]
    ring
  have h1 := measureReal_diff (μ:=μ) Set.inter_subset_left ((hB.diff hR).inter hC)
  have h2 := measureReal_diff (μ:=μ) Set.inter_subset_left ((hB.inter hR).inter hC)
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rw [c0,measureReal_compl hB,measureReal_univ_eq_one,bud]; rfl
  · rw [c1,h1,stop,hd]; simp +decide [weight]; ring
  · rw [c2,stop,hd]; rfl
  · rw [c3,h2,again,fuel,bud]; simp +decide [weight]; ring
  · rw [c4,again,fuel,bud]; rfl

theorem fresh {f : Ω → Fin 5} {Y : Ω → Ω} (hy : MeasurePreserving Y μ μ)
    (hf : IndepFun f Y μ) (hp : ∀ i,μ.real {w | f w=i}=weight a b s i) (i : Fin 5) :
    (μ.restrict {w | f w=i}).map Y = ENNReal.ofReal (weight a b s i) • μ := by
  apply Measure.ext
  intro E hE
  have hm := hf.measure_inter_preimage_eq_mul {i} E (measurableSet_singleton _) hE
  rw [Measure.map_apply hy.measurable hE,Measure.restrict_apply (hy.measurable hE),
    inter_comm,←hp,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _),Measure.smul_apply]
  rw [hy.measure_preimage hE.nullMeasurableSet] at hm
  exact hm

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {β g d : ℝ} {A Q : Set Ω} {Y : Ω → Ω} {j : Ω → J} {p : J → ℝ}

/-- The event classes and independent next-cycle draw determine a tape.
The probabilities p are conditional daughter hitting probabilities. -/
def retain (f : Race β d) (r : Race g d)
    (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hQ : MeasurableSet Q) (hA : MeasurableSet A)
    (bud : μ.real B = f.wins) (fuel : μ.real (B ∩ R) = μ.real B * r.wins)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hj : Measurable j)
    (stop : Thin μ s (B \ R) Q A j p) (again : Thin μ s (B ∩ R) Q A j p)
    (hy : MeasurePreserving Y μ μ) (hf : IndepFun (kind B R (Q ∩ A)) Y μ) :
    Tape μ f.wins r.wins s where
  ha := f.interior
  hb := r.interior
  hs := hs
  label := kind B R (Q ∩ A)
  draws := measurable_kind hB hR (hQ.inter hA)
  shift := Y
  seen := hy.measurable
  fresh := fresh hy hf (masses hB hR (hQ.inter hA) bud fuel
    (stop.accepted hj (hB.diff hR) hQ hA) (again.accepted hj (hB.inter hR) hQ hA))

end RenewableSelfRevision.HistoricalFamilyAudit
