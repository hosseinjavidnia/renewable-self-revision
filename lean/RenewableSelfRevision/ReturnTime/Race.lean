import RenewableSelfRevision.ReturnTime.Calendar
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
variable {S Ω : Type*} [MeasurableSpace Ω] {P : Chain S} {h : Mass S}

/-- A n j records state j at jump n before observation. B n j
records that observation wins the next race. Z is the state at
observation. Exact ties have zero probability. -/
structure Race (C : Calendar S) (P : Chain S) (h : Mass S) (i : S)
    (μ : Measure Ω) where
  A : ℕ → S → Set Ω
  B : ℕ → S → Set Ω
  Z : Ω → S
  initial : ∀ j, μ (A 0 j) = point i j
  advance : ∀ n j, μ (A (n+1) j) = ∑' k, μ (A n k)*go P h k j
  win : ∀ n j, μ (B n j) = μ (A n j)*take h j
  unique : ∀ j, Pairwise (Function.onFun Disjoint (fun n => B n j))
  seen : ∀ n j, MeasurableSet (B n j)
  finite : ∀ j, {w | Z w=j} =ᵐ[μ] ⋃ n, B n j
  sample_time : ∀ j, μ {w | Z w=j} = C.observed i j

namespace Race
variable {μ : Measure Ω} {C : Calendar S} {i : S} (R : Race C P h i μ)

theorem truncated (n : ℕ) (j : S) :
    ∑ k ∈ Finset.range n, μ (R.A k j) = arrivals P h i n j := by
  induction n generalizing j with
  | zero => simp [arrivals]
  | succ n ih =>
    rw [Finset.sum_range_succ',R.initial,arrivals,Pi.add_apply,add_comm]
    congr 1
    simp_rw [R.advance]
    unfold send
    simp_rw [←ih,Finset.sum_mul]
    generalize Finset.range n = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk hs => simp only [Finset.sum_insert hk,ENNReal.tsum_add,hs]

include R in
theorem measured (j : S) :
    C.observed i j = sample P h i j := by
  rw [←R.sample_time,measure_congr (R.finite j),measure_iUnion (R.unique j) (fun n => R.seen n j)]
  simp_rw [R.win,ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_eq_iSup_nat]
  simp_rw [R.truncated]
  rfl

theorem actual [Countable S] (D : Drift P h) (o : S)
    {ν : S → Measure Ω} (H : ∀ i, Race C P h i (ν i)) :
    ∃! p : Mass S, (∑' i, p i) = 1 ∧ ∀ t, send p (C.X t) = p := by
  obtain ⟨hu,_,hs,he⟩ := C.law_of_time D o (funext fun i => funext (H i).measured)
  exact ⟨stationary P h o,⟨hu,hs⟩,fun p hp => he p hp.1 hp.2⟩
end Race
end RenewableSelfRevision.ReturnTime
