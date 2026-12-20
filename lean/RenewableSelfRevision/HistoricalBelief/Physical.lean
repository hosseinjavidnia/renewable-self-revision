import RenewableSelfRevision.HistoricalBelief.Moment

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open MeasureTheory Set Finset
open scoped Matrix Classical ENNReal

variable {Ω S A O : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A] [Fintype O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Camera S A O} {π : Policy A O}
    {b : Belief S} {J : A → S → ℝ}

theorem partition {I : Type*} [Fintype I] {U : I → Set Ω}
    (hm : ∀ i, MeasurableSet (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    {V : Set Ω} (hv : MeasurableSet V) (hs : V ⊆ ⋃ i,U i) :
    μ.real V = ∑ i,μ.real (U i ∩ V) := by
  conv_lhs => rw [←inter_eq_self_of_subset_right hs,iUnion_inter]
  exact measureReal_iUnion_fintype (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
    (fun i => (hm i).inter hv)

/-- Disjoint active cells encode the entire paid history to date and current hidden state.
All transition assumptions are one-step joint laws on these cells. -/
structure Physical (μ : Measure Ω) (D : Camera S A O) (π : Policy A O)
    (b : Belief S) (J : A → S → ℝ) where
  cell : List (A × O) → S → Set Ω
  hit : ℕ → Set Ω
  act : ℕ → A → Set Ω
  cm : ∀ h i,MeasurableSet (cell h i)
  hm : ∀ n,MeasurableSet (hit n)
  am : ∀ n a,MeasurableSet (act n a)
  cd : ∀ h,Pairwise (Function.onFun Disjoint (cell h))
  wd : ∀ n,Pairwise (Function.onFun Disjoint
    (fun w : Fin n → A × O => ⋃ i,cell (List.ofFn w) i))
  ad : ∀ n,Pairwise (Function.onFun Disjoint (act n))
  init : ∀ i,μ.real (cell [] i) = b.val i
  past : ∀ h p j,cell (p::h) j ⊆ ⋃ i,cell h i
  forward : ∀ h i a o j,μ.real (cell h i ∩ cell ((a,o)::h) j) =
    π.k h a * (μ.real (cell h i) * D.K a o i j)
  pre : ∀ n,hit n ⊆ ⋃ w : Fin n → A × O,⋃ i,cell (List.ofFn w) i
  stop : ∀ n,Disjoint (hit n) (⋃ w : Fin (n+1) → A × O,⋃ i,cell (List.ofFn w) i)
  paid : ∀ n,hit n ⊆ ⋃ a,act n a
  final : ∀ h i a,μ.real (act h.length a ∩ (cell h i ∩ hit h.length)) =
    π.k h a * (μ.real (cell h i) * J a i)

namespace Physical
variable (F : Physical μ D π b J)

def active (n : ℕ) := ⋃ w : Fin n → A × O,⋃ i,F.cell (List.ofFn w) i

omit [IsProbabilityMeasure μ] in
theorem nested : Antitone F.active := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  rw [List.ofFn_succ] at hj
  exact mem_iUnion.mpr ⟨_,F.past _ _ _ hj⟩

omit [IsProbabilityMeasure μ] in
theorem splitHit : Pairwise (Function.onFun Disjoint F.hit) := by
  intro n m h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (F.stop n).mono_right ((F.pre m).trans (F.nested h))
  exact ((F.stop m).mono_right ((F.pre n).trans (F.nested h))).symm

theorem state (h : List (A × O)) (i : S) : μ.real (F.cell h i) = D.raw π b h i := by
  induction h generalizing i with
  | nil => simp [F.init,Camera.raw,Camera.factor,Camera.joint]
  | cons p t ih =>
    obtain ⟨a,o⟩ := p
    rw [partition (F.cm t) (F.cd t) (F.cm _ _) (F.past _ _ _)]
    simp only [F.forward,ih,Camera.step,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,
      mul_sum]

theorem live (n : ℕ) :
    μ.real (F.active n) = ∑ w : Fin n → A × O,∑ i,D.raw π b (List.ofFn w) i := by
  rw [active,measureReal_iUnion_fintype (F.wd n) (fun w => MeasurableSet.iUnion (F.cm _))]
  exact sum_congr rfl fun w _ =>
    (measureReal_iUnion_fintype (F.cd _) (F.cm _)).trans (sum_congr rfl fun i _ => F.state _ _)

theorem infinite : μ.real (⋂ n,F.active n) = D.problem.forever π b :=
  D.infinite_law π b μ _ F.nested (fun _ => MeasurableSet.iUnion
    fun _ => MeasurableSet.iUnion (F.cm _)) F.live

theorem terminal (n : ℕ) : μ.real (F.hit n) = D.flux π b J n := by
  rw [partition (fun w => MeasurableSet.iUnion (F.cm _)) (F.wd n) (F.hm n) (F.pre n),
    Camera.flux]
  apply sum_congr rfl
  intro w _
  let h := List.ofFn w
  rw [partition (F.cm h) (F.cd h) ((MeasurableSet.iUnion (F.cm h)).inter (F.hm n))
    inter_subset_left]
  simp only [Camera.debit,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←inter_assoc,inter_eq_self_of_subset_left (subset_iUnion (F.cell h) i)]
  rw [partition (F.am n) (F.ad n) ((F.cm h i).inter (F.hm n))
    (inter_subset_right.trans (F.paid n))]
  apply sum_congr rfl
  intro a _
  simpa [h,F.state] using F.final h i a

end Physical
end RenewableSelfRevision.HistoricalBelief
