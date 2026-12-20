import RenewableSelfRevision.Verified.Population.Establishment

/-! Measurability of each observed record, even on the exceptional tapes
where the recursive coding supplies its default value. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

local instance : Countable Channel := ⟨Population.order,order_inj⟩

theorem fiber (a : Rates) (s : State) (k : Option Channel) :
    MeasurableSet {x | pick a s x = k} := by
  cases k with
  | none =>
    have h : {x | pick a s x = none} = (⋃ i ∈ active s,band a s i)ᶜ := by
      ext x
      simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion,pick]
      split_ifs <;> simp_all
    rw [h]
    exact (MeasurableSet.biUnion (active s).countable_toSet (fun _ _ => measurableSet_Ioc)).compl
  | some i =>
    by_cases h : i ∈ active s
    · have h' : {x | pick a s x = some i} = band a s i := by
        ext x
        exact ⟨fun hw => (selected a s hw).2,picked a s h⟩
      rw [h']
      exact measurableSet_Ioc
    · have h' : {x | pick a s x = some i} = ∅ := by
        ext x
        exact iff_of_false (fun hw => h (selected a s hw).1) (by simp)
      rw [h']
      exact MeasurableSet.empty

theorem patch {A : Type} (a : Rates) (s : State) (f : Option Channel → Tree → A)
    (B : Set A) (hf : ∀ k, MeasurableSet (f k ⁻¹' B)) :
    MeasurableSet ((fun w => f (pick a s (root w).2) w) ⁻¹' B) := by
  have he : (fun w => f (pick a s (root w).2) w) ⁻¹' B =
      ⋃ k, {w | pick a s (root w).2 = k} ∩ (f k ⁻¹' B) := by
    ext w
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k => (root_meas.snd (fiber a s k)).inter (hf k)

variable (f : Bool → Rates)

theorem state_meas (s : Option Person) (i : Node) (B : Set (Option Person)) :
    MeasurableSet {w | (forest f).state s w i ∈ B} := by
  induction i generalizing s with
  | nil =>
    by_cases h : s ∈ B <;> simp [Model.state,h]
  | cons b i ih =>
    cases s with
    | none =>
      by_cases h : (none : Option Person) ∈ B <;> simp [Model.dead,h]
    | some p =>
      exact patch (f p.1) p.2
        (fun k w => (forest f).state (k.bind (fun c => next p.1 p.2 c b)) (sub b w) i)
        B fun _ => sub_meas b (ih _)

theorem wait_meas (s : Option Person) : Measurable ((forest f).wait s) := by
  unfold Model.wait
  fun_prop

theorem stamp_meas (s : Option Person) (i : Node) :
    Measurable (fun w => (forest f).stamp s w i) := by
  induction i generalizing s with
  | nil => exact measurable_const
  | cons b i ih =>
    apply (wait_meas f s).add
    cases s with
    | none => exact (ih none).comp (sub_meas b)
    | some p =>
      intro B hB
      exact patch (f p.1) p.2
        (fun k w => (forest f).stamp (k.bind (fun c => next p.1 p.2 c b)) (sub b w) i)
        B fun _ => sub_meas b (ih _ hB)

theorem finish_meas (s : Option Person) (i : Node) :
    Measurable (fun w => (forest f).finish s w i) := by
  have he : (fun w => (forest f).finish s w i) =
      fun w => (forest f).stamp s w (i++[false]) :=
    funext fun w => ((forest f).transitions s w i false).2.symm
  rw [he]
  exact stamp_meas f _ _

theorem started_meas (s : Option Person) (T : ℝ) (i : Node) :
    MeasurableSet {w | i ∈ (forest f).started s w T} :=
  (state_meas f s i {none}ᶜ).inter (measurableSet_le (stamp_meas f s i) measurable_const)

theorem completed_meas (s : Option Person) (T : ℝ) (i : Node) :
    MeasurableSet {w | i ∈ (forest f).completed s w T} :=
  (state_meas f s i {none}ᶜ).inter (measurableSet_le (finish_meas f s i) measurable_const)

theorem occupied_meas (s : Option Person) (T : ℝ) (i : Node) :
    MeasurableSet {w | i ∈ (forest f).occupied s w T} :=
  (started_meas f s T i).inter (measurableSet_lt measurable_const (finish_meas f s i))

theorem generations_meas (s : Option Person) :
    MeasurableSet {w | (forest f).generations s w} := by
  have he : {w | (forest f).generations s w} =
      ⋂ n : ℕ, ⋃ i : Node, {w | n ≤ i.count true ∧ (forest f).state s w i ≠ none} := by
    ext w
    simp [Model.generations]
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_
  by_cases h : n ≤ i.count true
  · simp only [h,true_and]
    exact state_meas f s i {none}ᶜ
  · simp [h]

end Population
