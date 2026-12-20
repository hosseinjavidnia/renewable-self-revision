import RenewableSelfRevision.HistoricalBelief.Fibers

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Construction
open MeasureTheory Set Sampler
open scoped ENNReal Classical
variable {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [MeasurableSpace (Outcome S A O)] [MeasurableSingletonClass (Outcome S A O)]

omit [Fintype A] [Fintype O] in
theorem history (w : List (A × O)) (i : S) :
    MeasurableSet[prior (Outcome S A O) (old S A O w.length)] (cell w i) := by
  induction w generalizing i with
  | nil =>
    rw [cell]
    exact seen _ (show (none : Root S A O) ∈ old S A O 0 from trivial)
  | cons p w ih =>
    obtain ⟨a,o⟩ := p
    have hu : old S A O w.length ⊆ old S A O (w.length+1) := by
      rintro (_|⟨t,j⟩) hx
      · trivial
      exact Nat.lt_succ_of_lt hx
    rw [cell,List.length_cons]
    apply MeasurableSet.iUnion
    intro j
    exact (more (X:=Outcome S A O) hu _ (ih j)).inter
      (seen _ (show some (w,j) ∈ old S A O (w.length+1) from Nat.lt_succ_self _))

omit [Fintype A] [Fintype O] in
theorem measured (w : List (A × O)) (i : S) : MeasurableSet (cell w i) :=
  Sampler.le _ _ (history w i)

theorem measuredReply (n : ℕ) (a : A) (s : Response S O) :
    MeasurableSet (reply n a s) := by
  apply MeasurableSet.iUnion
  intro w
  apply MeasurableSet.iUnion
  intro i
  exact (measured _ _).inter ((measurable_pi_apply _) (measurableSet_singleton _))

variable (D : Camera S A O) (π : Policy A O) (b : Belief S) (J : A → S → ℝ) (h : legal D J)

def realize : Physical (path D π b J h) D π b J where
  cell := cell
  hit := hit S A O
  act := act S O
  cm := measured
  hm n := MeasurableSet.iUnion fun _ => measuredReply n _ _
  am n a := MeasurableSet.iUnion fun _ => measuredReply n a _
  cd _ _ _ hij := Set.disjoint_left.mpr fun _ hi hj => hij (unique rfl hi hj).2
  wd n := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact huv (List.ofFn_injective (unique (by simp) hi hj).1)
  ad _ := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact hab (single hi hj).1
  init i := by
    have he := cost D π b J h none (.inl i) (E:=univ) (R:=∅) (by simp) MeasurableSet.univ
    simpa [weight,cell] using he
  past := past
  forward w i a o j := by
    rw [next,cost _ _ _ _ _ _ _ (R:=old S A O w.length)
      (show ¬w.length < w.length from lt_irrefl _) (history _ _),weight,chance]
    ring
  pre n := by
    apply iUnion_subset
    intro a
    exact iUnion_mono fun _ => iUnion_mono fun _ => inter_subset_left
  stop := stop
  paid n := iUnion_mono fun _ => subset_iUnion _ _
  final w i a := by
    rw [terminal,cost _ _ _ _ _ _ _ (R:=old S A O w.length)
      (show ¬w.length < w.length from lt_irrefl _) (history _ _),weight,chance]
    ring

end RenewableSelfRevision.HistoricalBelief.Construction
