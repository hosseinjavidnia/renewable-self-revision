import RenewableSelfRevision.Learning.Selection

open MeasureTheory ProbabilityTheory Set Real RenewableSelfRevision.Learning
open scoped ENNReal

noncomputable section

namespace RenewableSelfRevision.Admission

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {ι : Type*} [Fintype ι]

abbrev Program (Z U : Type*) (L : ℕ) := (Fin L → Z) → U

theorem pool (Z U : Type*) [Fintype Z] [DecidableEq Z] [Fintype U] (L : ℕ) :
    Fintype.card (Program Z U L) = Fintype.card U ^ (Fintype.card Z ^ L) := by
  simp [Program]

def Bad (T : ι → Trials μ F) (η : ℝ) :=
  ⋃ i, ⋃ n, missed (T i) (η / Fintype.card ι) n

theorem simultaneous [Nonempty ι] [IsProbabilityMeasure μ] (T : ι → Trials μ F)
    {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) : μ.real (Bad T η) ≤ η := by
  have hc : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card ι := by linarith
  have hp' : η / Fintype.card ι ≤ 1 := (div_le_one hp).mpr (h1.trans hc)
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => coverage (T i) (div_pos hη hp) hp').trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hp.ne']

def a (R : ℕ) (η n : ℝ) := sqrt (2*log (2*R*n*(n+1)/η)/n)

theorem a_eq {R : ℕ} (η n : ℝ) : a R η n = radius (η/R) n := by
  unfold a radius
  rw [div_div_eq_mul_div]
  ring_nf

theorem paired {x y x' y' b c : ℝ} (hx : |x-x'| ≤ b) (hy : |y-y'| ≤ c) :
    |(((x+1)/2 - (y+1)/2) - ((x'+1)/2 - (y'+1)/2))| ≤ b/2+c/2 := by
  rw [abs_le] at *
  constructor <;> linarith

def cost (T : Trials μ F) (k : ℕ) (ω : Ω) (β : ℕ → ℝ) :=
  ∑ j ∈ Finset.range k, T.keep j ω * β j

def valid (T : Trials μ F) (k : ℕ) (ω : Ω) (d : ℝ) (β : ℕ → ℝ) :=
  ∀ j < k, T.keep j ω = 1 → |T.mean j ω - d| ≤ β j

theorem transfer (T : Trials μ F) {k : ℕ} {ω : Ω} {d : ℝ} {β : ℕ → ℝ}
    (h : valid T k ω d β) :
    |meanScore T k ω - retained T k ω * d| ≤ cost T k ω β := by
  rw [meanScore, retained, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rcases T.keep_cases j ω with h' | h'
  · simp [h']
  · simpa only [h', one_mul] using h j (Finset.mem_range.mp hj) h'

theorem centered (T : ι → Trials μ F) {η : ℝ} {ω : Ω} (h : ω ∉ Bad T η)
    (i : ι) (k : ℕ) (hn : 0 < retained (T i) k ω) :
    |rawScore (T i) k ω - meanScore (T i) k ω| ≤
      retained (T i) k ω * a (Fintype.card ι) η (retained (T i) k ω) := by
  rw [a_eq, ← score_eq]
  by_contra! h'
  obtain ⟨n, he⟩ := natural_count (T i) k ω
  cases n with
  | zero => simp [he] at hn
  | succ n =>
    rw [Nat.cast_succ] at he
    exact h (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, k, he, by rw [← he]; exact h'.le⟩⟩)

def average (T : Trials μ F) (k : ℕ) (ω : Ω) : ℝ := rawScore T k ω / retained T k ω

def width (T : Trials μ F) (k : ℕ) (ω : Ω) (β : ℕ → ℝ) (R : ℕ) (η : ℝ) :=
  a R η (retained T k ω) + cost T k ω β / retained T k ω

theorem enclosure (T : ι → Trials μ F) {η : ℝ} {ω : Ω} (h : ω ∉ Bad T η)
    (i : ι) (k : ℕ) (hn : 0 < retained (T i) k ω) {d : ℝ} {β : ℕ → ℝ}
    (hv : valid (T i) k ω d β) :
    |average (T i) k ω - d| ≤ width (T i) k ω β (Fintype.card ι) η := by
  have h1 := centered T h i k hn
  have h2 := transfer (T i) hv
  unfold average width
  rw [abs_le] at *
  constructor <;> field_simp <;> linarith

theorem screen {x w d : ℝ} (h : |x-d| ≤ w) :
    (0 < x-w → 0 < d) ∧ (2*w < d → 0 < x-w) := by
  rw [abs_le] at h
  constructor <;> intro <;> linarith

theorem widen (T : Trials μ F) {k : ℕ} {ω : Ω} (hn : 0 < retained T k ω)
    {β β' : ℕ → ℝ} (hw : ∀ j < k, T.keep j ω = 1 → β j ≤ β' j) (R : ℕ) (η : ℝ) :
    width T k ω β R η ≤ width T k ω β' R η := by
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hn.le
  apply Finset.sum_le_sum
  intro j hj
  rcases T.keep_cases j ω with h | h
  · simp [h]
  · simpa only [h, one_mul] using hw j (Finset.mem_range.mp hj) h

end RenewableSelfRevision.Admission
