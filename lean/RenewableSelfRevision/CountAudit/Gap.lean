import RenewableSelfRevision.Counting.Theorem

/-! Probability of continued service with infinitely many marked changes,
starting outside as well as inside recurrent classes. N retains exactly
the successful steps without a mark. At delay n subtract the probability
of eternal silent service beginning there. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Changes
open Renewal Matrix Filter Topology
open scoped Classical
variable {S : Type} [Fintype S] {M N : Matrix S S ℝ}

structure Split (M N : Matrix S S ℝ) : Prop where
  nn : ∀ i j, 0 ≤ N i j
  le : ∀ i j, N i j ≤ M i j
  cap : ∀ i, ∑ j, M i j ≤ 1

variable (p : Split M N)

def gap (M N : Matrix S S ℝ) (n : ℕ) (x : S) :=
  survival M x - (M^n *ᵥ survival N) x

def remaining (M N : Matrix S S ℝ) (x : S) := ⨅ n, gap M N n x

theorem step (n : ℕ) (x : S) (h : ∀ i j, 0 ≤ M i j) (hs : ∀ i, ∑ j, M i j ≤ 1) :
    gap M N (n+1) x = ∑ y, M x y * gap M N n y := by
  rw [gap,survival_harmonic h hs x,pow_succ',←mulVec_mulVec]
  simp only [mulVec,dotProduct,gap,mul_sub,Finset.sum_sub_distrib]

include p

theorem Split.pos (i j : S) : 0 ≤ M i j := (p.nn i j).trans (p.le i j)
theorem Split.small (i : S) : ∑ j, N i j ≤ 1 := smaller_row p.cap p.le i

theorem Split.survives (x : S) : survival N x ≤ survival M x := by
  refine le_of_tendsto_of_tendsto' (tail_limit p.nn p.small x) (tail_limit p.pos p.cap x) ?_
  intro n
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [tailWeight]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul (p.le x i) (ih i) (tail_nonneg p.nn n i) (p.pos x i)

theorem Split.nonnegative (n : ℕ) (x : S) : 0 ≤ gap M N n x := by
  induction n generalizing x with
  | zero => simpa [gap] using sub_nonneg.mpr (p.survives x)
  | succ n ih =>
    rw [step n x p.pos p.cap]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (p.pos x i) (ih i)

theorem Split.decreasing (x : S) : Antitone (fun n => gap M N n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero =>
    simp only [gap,pow_zero,one_mulVec,zero_add,pow_one]
    apply sub_le_sub_left
    nth_rw 1 [survival_harmonic p.nn p.small x]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p.le x i)
      (survival_nonneg p.nn p.small i)
  | succ n ih =>
    rw [step (n+1) x p.pos p.cap,step n x p.pos p.cap]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (p.pos x i)

theorem Split.limit (x : S) :
    Tendsto (fun n => gap M N n x) atTop (𝓝 (remaining M N x)) := by
  apply tendsto_atTop_ciInf (p.decreasing x)
  exact ⟨0,by rintro _ ⟨n,rfl⟩; exact p.nonnegative n x⟩

theorem Split.bounds (x : S) : 0 ≤ remaining M N x ∧ remaining M N x ≤ 1 := by
  refine ⟨ge_of_tendsto' (p.limit x) (fun n => p.nonnegative n x),?_⟩
  have he : gap M N 0 x ≤ 1 := by
    simpa [gap] using (sub_le_self (survival M x) (survival_nonneg p.nn p.small x)).trans
      (survival_le p.pos p.cap x)
  exact le_of_tendsto' (p.limit x) fun _ => (p.decreasing x (Nat.zero_le _)).trans he

theorem Split.harmonic (x : S) :
    remaining M N x = ∑ y, M x y * remaining M N y := by
  have a := (p.limit x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique a
  simp only [Function.comp_def,step _ _ p.pos p.cap]
  exact tendsto_finset_sum _ (fun y _ => (p.limit y).const_mul (M x y))

theorem Split.on_class {C : Set S} (hc : Class M C) {x : S} (hx : x ∈ C) :
    remaining M N x = if ∃ i ∈ C, ∃ j, N i j < M i j then 1 else 0 := by
  have hg (n : ℕ) (i : S) (hi : i ∈ C) :
      gap M N n i = if ∃ a ∈ C, ∃ b, N a b < M a b then 1 else 0 := by
    induction n generalizing i with
    | zero =>
      rw [gap,pow_zero,one_mulVec,stochastic_survival p.pos p.cap hc.closed i hi]
      split
      · next h => rw [unmarked_zero hc p.cap p.nn p.le h hi,sub_zero]
      next h => rw [unmarked_full hc p.cap p.nn p.le h hi,sub_self]
    | succ n ih =>
      rw [step _ _ p.pos p.cap]
      conv_rhs => rw [← one_mul (if ∃ a ∈ C, ∃ b, N a b < M a b then (1:ℝ) else 0),
        ← (hc.closed i hi).1,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (p.pos i j).eq_or_lt with hz | hp
      · rw [←hz,zero_mul,zero_mul]
      rw [ih j ((hc.closed i hi).2 j hp),(hc.closed i hi).1]
  exact tendsto_nhds_unique (p.limit x)
    (tendsto_const_nhds.congr (fun n => (hg n x hx).symm))

end RenewableSelfRevision.Counting.Changes
