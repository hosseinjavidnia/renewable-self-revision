import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

structure Assay (μ : Measure Ω) (F : Filtration ℕ m) where
  bit : ℕ → Ω → ℝ
  p : ℕ → Ω → ℝ
  paid : ℕ → Ω → ℝ
  binary : ∀ i ω, bit i ω = 0 ∨ bit i ω = 1
  rate : ∀ i ω, p i ω ∈ Icc (0:ℝ) 1
  scored : ∀ i ω, paid i ω = 0 ∨ paid i ω = 1
  observed : ∀ i, Measurable[F (i+1)] (bit i)
  expected : ∀ i, Measurable[F i] (p i)
  completion : ∀ i, Measurable[F (i+1)] (paid i)
  centered : ∀ i, ∀ A : Set Ω, MeasurableSet[F i] A →
    ∀ H : Ω → ℝ, Measurable[F i] H → (∃ B : ℝ, ∀ ω, |H ω| ≤ B) →
    ∫ ω in A, H ω * (paid i ω * (bit i ω - p i ω)) ∂μ = 0

def Assay.lift (T : Assay μ F) : Trials μ F where
  mark i ω := 2*T.bit i ω-1
  mean i ω := 2*T.p i ω-1
  keep := T.paid
  mark_bound i ω := by rcases T.binary i ω with h|h <;> norm_num [h]
  mean_bound i ω := by
    obtain ⟨hl,hu⟩ := T.rate i ω
    rw [abs_le]
    constructor <;> linarith
  keep_cases := T.scored
  observed i := (measurable_const.mul (T.observed i)).sub measurable_const
  expected i := (measurable_const.mul (T.expected i)).sub measurable_const
  completion := T.completion
  centered i A hA H hH hB := by
    obtain ⟨B,hB⟩ := hB
    have hh := T.centered i A hA (fun ω => H ω*2) (hH.mul measurable_const)
      ⟨B*2,fun ω => by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_right (hB ω) (by norm_num)⟩
    convert hh using 1
    congr 1
    ext ω
    ring

def Assay.select (T : Assay μ F) (C : ℕ → Set Ω) (hc : ∀ i, MeasurableSet[F i] (C i)) :
    Assay μ F where
  bit := T.bit
  p := T.p
  paid i := (C i).indicator (T.paid i)
  binary := T.binary
  rate := T.rate
  scored i ω := by
    by_cases h : ω ∈ C i
    · simpa only [indicator_of_mem h] using T.scored i ω
    exact Or.inl (indicator_of_notMem h _)
  observed := T.observed
  expected := T.expected
  completion i := (T.completion i).indicator ((F.mono (Nat.le_succ i)) _ (hc i))
  centered i A hA H hH hB := by
    obtain ⟨B,hB⟩ := hB
    have hh := T.centered i A hA ((C i).indicator H) (hH.indicator (hc i))
      ⟨B,fun ω => by
        by_cases h : ω ∈ C i
        · rw [indicator_of_mem h];exact hB ω
        rw [indicator_of_notMem h,abs_zero]
        exact (abs_nonneg _).trans (hB ω)⟩
    convert hh using 1
    congr 1
    ext ω
    by_cases h : ω ∈ C i <;> simp [h]

def Assay.start (T : Assay μ F) (a : ℕ) :=
  T.select (fun i => {_ω | a ≤ i+1}) (fun i => by
    by_cases h : a ≤ i+1 <;> simp [h])

def Assay.skip (T : Assay μ F) (k : ℕ) :=
  T.select (fun i => {ω | (k:ℝ) ≤ retained T.lift i ω})
    (fun i => measurableSet_le measurable_const (retained_measurable T.lift i))

def count (T : Assay μ F) := retained T.lift

def empirical (T : Assay μ F) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, T.paid i ω*T.bit i ω) / count T n ω

def average (T : Assay μ F) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, T.paid i ω*T.p i ω) / count T n ω

theorem score_identity (T : Assay μ F) (n : ℕ) (ω : Ω) (hn : 0 < count T n ω) :
    centeredScore T.lift n ω = 2*count T n ω*(empirical T n ω - average T n ω) := by
  rw [empirical,average,←sub_div,mul_assoc,mul_div_cancel₀ _ hn.ne',
    ←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [increment,Assay.lift];ring


theorem count_succ (T : Assay μ F) (n : ℕ) (ω : Ω) :
    count T (n+1) ω = count T n ω + T.paid n ω :=
  Finset.sum_range_succ _ _

theorem skip_paid (T : Assay μ F) (k n : ℕ) (ω : Ω) :
    (T.skip k).paid n ω = if k ≤ count T n ω then T.paid n ω else 0 := by
  simp [Assay.skip,Assay.select,count,Set.indicator]

theorem skip_count (T : Assay μ F) (k n : ℕ) (ω : Ω) :
    count (T.skip k) n ω = max 0 (count T n ω - k) := by
  induction n with
  | zero => simp [count,retained]
  | succ n ih =>
    rw [count_succ,ih,count_succ,skip_paid]
    by_cases h : k ≤ count T n ω
    · have h' : (k:ℝ) ≤ count T n ω + T.paid n ω := h.trans (le_add_of_nonneg_right
        (by rcases T.scored n ω with h|h <;> simp [h]))
      rw [if_pos h,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr h')]
      ring
    obtain ⟨l,hl⟩ := natural_count T.lift n ω
    change count T n ω = (l:ℝ) at hl
    have hh : l < k := by exact_mod_cast (show (l:ℝ) < k by rw [←hl];exact lt_of_not_ge h)
    have h' : count T n ω + 1 ≤ k := by rw [hl];exact_mod_cast hh
    have h'' : T.paid n ω ≤ 1 := by rcases T.scored n ω with h|h <;> simp [h]
    rw [if_neg h,max_eq_left (by linarith),max_eq_left (by linarith),add_zero]

theorem transfer (T : Assay μ F) {n : ℕ} {ω : Ω} (hn : 0 < count T n ω)
    {p r : ℝ} (D : ℕ → ℝ)
    (hs : |empirical T n ω - average T n ω| ≤ r)
    (hd : ∀ i < n, T.paid i ω = 1 → |T.p i ω - p| ≤ D i) :
    |empirical T n ω - p| ≤ r +
      (∑ i ∈ Finset.range n, T.paid i ω * D i) / count T n ω := by
  refine (abs_sub_le _ (average T n ω) _).trans (add_le_add hs ?_)
  rw [average,div_sub' hn.ne',abs_div,abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  change |(∑ i ∈ Finset.range n, T.paid i ω*T.p i ω) -
    (∑ i ∈ Finset.range n, T.paid i ω)*p| ≤ _
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rcases T.scored i ω with h|h
  · simp [h]
  simpa only [h,one_mul] using hd i (Finset.mem_range.mp hi) h

theorem average_const (T : Assay μ F) {n : ℕ} {ω : Ω} (hn : 0 < count T n ω)
    {p : ℝ} (hp : ∀ i < n, T.paid i ω = 1 → T.p i ω = p) :
    average T n ω = p := by
  rw [average,div_eq_iff hn.ne',mul_comm]
  change _ = (∑ i ∈ Finset.range n, T.paid i ω)*p
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases T.scored i ω with h|h
  · simp [h]
  rw [hp i (Finset.mem_range.mp hi) h]

theorem empirical_range (T : Assay μ F) {n : ℕ} {ω : Ω} (hn : 0 < count T n ω) :
    empirical T n ω ∈ Icc (0:ℝ) 1 := by
  unfold empirical
  rw [mem_Icc,div_le_one hn]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by
      rcases T.scored i ω with h|h <;> rcases T.binary i ω with k|k <;> simp [h,k]) hn.le
  exact Finset.sum_le_sum fun i _ => show T.paid i ω*T.bit i ω ≤ T.paid i ω by
    rcases T.scored i ω with h|h <;> rcases T.binary i ω with k|k <;> simp [h,k]

end RenewableSelfRevision.Predictor
