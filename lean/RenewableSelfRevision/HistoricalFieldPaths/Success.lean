import RenewableSelfRevision.HistoricalFieldPaths.Hit

/-! A successful entrance is known at its first time even if either target
can be missed forever. A simultaneous entrance would not qualify. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hit
open Sample HistoricalFieldClosure.Stopping
variable {E : Type*} [TopologicalSpace E] (B : Set E)

variable (D : Set E)

def success := occurs B ∩ {z | z ∈ occurs D → τ B z < τ D z}

theorem win {z : ℕ → Memory E} {s t : ℝ} (hst : s ≤ t)
    (hz : z ∈ byTime B s \ byTime D s) : z ∈ success B D ∩ {z | τ B z ≤ t} := by
  refine ⟨⟨hz.1.1,fun hd => ?_⟩,(show τ B z ≤ s from hz.1.2).trans hst⟩
  exact lt_of_le_of_lt hz.1.2 (lt_of_not_ge (fun he => hz.2 ⟨hd,he⟩))

theorem identify (t : ℝ) :
    success B D ∩ {z | τ B z ≤ t} =
      (byTime B t \ byTime D t) ∪
        ⋃ n, ⋃ k, {z | atGrid n k ≤ t ∧ z ∈ byTime B (atGrid n k) \ byTime D (atGrid n k)} := by
  ext z
  simp only [mem_union,mem_iUnion,mem_setOf_eq]
  refine ⟨fun hz => ?_,?_⟩
  · by_cases hd : z ∈ byTime D t
    · have hlt : τ B z < τ D z := hz.1.2 hd.1
      have hh := (upper_right (nonneg B z) 0)
      simp only [add_zero] at hh
      obtain ⟨n,hn⟩ := ((tendsto_nhdsWithin_iff.mp hh).1.eventually (gt_mem_nhds hlt)).exists
      have hn' : atGrid n (index n (τ B z)) < τ D z := hn
      refine Or.inr ⟨n,index n (τ B z),hn'.le.trans hd.2,
        ⟨hz.1.1,(index_le _ _ _).mp le_rfl⟩,fun h => ?_⟩
      exact (not_le.mpr hn') h.2
    exact Or.inl ⟨⟨hz.1.1,hz.2⟩,hd⟩
  rintro (h|⟨n,k,h,h'⟩)
  · exact win B D le_rfl h
  exact win B D h h'

theorem successful [MeasurableSpace E] [BorelSpace E] (hb : IsClopen B) (hd : IsClopen D) :
    AtTime (filtration E) (τ B) (success B D) := by
  intro t ht
  have hm {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ t) :
      MeasurableSet[filtration E t] (byTime B u \ byTime D u) :=
    (filtration E).mono hu' _ ((adapted B hb u hu).diff (adapted D hd u hu))
  rw [identify]
  refine (hm ht le_rfl).union (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => ?_)
  by_cases h : atGrid n k ≤ t
  · simpa only [h,true_and,setOf_mem_eq] using hm (by unfold atGrid;positivity) h
  simp [h]

end Hit

namespace Construction
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] in
theorem clopen (J : Set I) : IsClopen {x : State I X ι | x.1 ∈ J} :=
  (isClopen_discrete J).preimage continuous_fst

theorem formation (x : State I X ι) (u : ℝ) (hu : 0 ≤ u)
    {B D : Set (State I X ι)} (hb : IsClopen B) (hd : IsClopen D) :
    ((law C G b m c x).restrict (Hit.success B D)).map
      (fun z => Sample.X z (Hit.τ B z+u)) =
      ((law C G b m c x).restrict (Hit.success B D)).bind
        (fun z => C.kernel G b m c u (Sample.X z (Hit.τ B z))) :=
  restart C G b m c x u hu (Hit.measurable B hb) (Hit.nonneg B) (Hit.successful B D hb hd)

end Construction

end RenewableSelfRevision.HistoricalFieldPaths
