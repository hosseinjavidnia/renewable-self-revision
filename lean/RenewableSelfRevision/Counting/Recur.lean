import RenewableSelfRevision.Counting.Observed

/-! Recurrence of the change itself inside a closed stochastic class.
Observe K on all successful periods and N on those without the mark.
Use actual endpoints at every possible starting index. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {k : Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}
open Matrix Renewal
variable [Fintype S] [MeasurableSingletonClass S] {M : Matrix S S ℝ} {u : S → ℝ}
variable {N : Matrix S S ℝ} {C : Set S}
  {l : Kernel S S} {change : ℕ → Set Ω}

def quiet (change : ℕ → Set Ω) (n m : ℕ) :=
  {ω | ∀ j < m, ω ∉ change (n+j)}

omit [MeasurableSpace Ω] in
theorem quiet_forever (n : ℕ) :
    (⋂ m, quiet change n m) = {ω | ¬ ∃ j, ω ∈ change (n+j)} := by
  ext ω
  simp only [mem_iInter,quiet,mem_setOf_eq,not_exists]
  exact ⟨fun h j => h (j+1) j (Nat.lt_succ_self j),fun h _ j _ => h j⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem supported_pow (p : Class M C) (h : ∀ i j, 0 ≤ M i j)
    (hu : ∀ i, i ∉ C → u i = 0)
    (n : ℕ) (i : S) (hi : i ∉ C) : (u ᵥ* M^n) i = 0 := by
  induction n generalizing i with
  | zero => simpa using hu i hi
  | succ n ih =>
    rw [pow_succ,← vecMul_vecMul,vecMul,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ C
    · have he := (h j i).eq_of_not_lt fun e => hi ((p.closed j hj).2 _ e)
      rw [← he,mul_zero]
    · rw [ih j hj,zero_mul]

variable [IsProbabilityMeasure μ]

theorem recurring (p : Class M C) (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i, ∑ j, M i j ≤ 1) (hle : ∀ i j, N i j ≤ M i j)
    (hu : ∀ i, i ∉ C → u i = 0)
    (h : ∀ n : ℕ, Observed μ (fun j => X (n+j)) (quiet change n) l N (u ᵥ* M^n)) :
    (∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ j, ω ∈ change (n+j)) ↔
      ∃ i ∈ C, ∃ j, N i j < M i j := by
  rw [ae_all_iff]
  have he (n : ℕ) :
      (∀ᵐ ω ∂μ, ∃ j, ω ∈ change (n+j)) ↔
        ENNReal.ofReal (∑ i, (u ᵥ* M^n) i * survival N i) = 0 := by
    rw [ae_iff,← (h n).limit,quiet_forever]
  constructor
  · intro hrec
    by_contra hb
    have hz := (he 0).mp (hrec 0)
    have ho : (∑ i, (u ᵥ* M^0) i * survival N i) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (h 0).unit
      intro i _
      by_cases hi : i ∈ C
      · rw [unmarked_full p hs (h 0).nn hle hb hi,mul_one]
      · rw [supported_pow p hm hu 0 i hi,zero_mul]
    rw [ho] at hz
    simp at hz
  · intro hrec n
    apply (he n).mpr
    have hz : (∑ i, (u ᵥ* M^n) i * survival N i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ C
      · rw [unmarked_zero p hs (h n).nn hle hrec hi,mul_zero]
      · rw [supported_pow p hm hu n i hi,zero_mul]
    simp [hz]

end RenewableSelfRevision.Counting
