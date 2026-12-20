import RenewableSelfRevision.Response.HalfNormal
noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {z δ w α : ℝ}
namespace Assay
variable (T : Assay μ F)

def route (C : ℕ → Set Ω) (hc : ∀ i, MeasurableSet[F i] (C i)) : Assay μ F where
  mark := T.mark
  mean := T.mean
  keep i := (C i).indicator (T.keep i)
  mark_bound := T.mark_bound
  mean_bound := T.mean_bound
  keep_cases i ω := by
    by_cases h : ω ∈ C i
    · simpa only [indicator_of_mem h] using T.keep_cases i ω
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
  beta := T.beta
  beta_nn := T.beta_nn
  beta_seen := T.beta_seen

theorem null_route (C : ℕ → Set Ω) (hc : ∀ i, MeasurableSet[F i] (C i))
    (h : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C i → T.keep i ω = 1 → T.mean i ω ≤ T.beta i ω) :
    (T.route C hc).Null := by
  intro i
  filter_upwards [h i] with ω hω
  intro hi
  change (C i).indicator (T.keep i) ω = 1 at hi
  by_cases hC : ω ∈ C i
  · rw [indicator_of_mem hC] at hi
    exact hω hC hi
  simp [hC] at hi

def gain (k : ℕ) := (1/2:ℝ)^(k+1)

theorem gain_range (k : ℕ) : gain k ∈ Set.Ioo 0 1 :=
  ⟨by unfold gain; positivity,pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)⟩

def trace (k : ℕ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun ω => (1-gain k*T.keep i ω)*trace k i ω+
      gain k*T.keep i ω*(T.mark i ω-T.beta i ω)

theorem trace_bound (k i : ℕ) {b : ℝ} (hb : 0 ≤ b) (hβ : ∀ j ω, T.beta j ω ≤ b) (ω : Ω) :
    T.trace k i ω ∈ Set.Icc (-1-b) 1 := by
  induction i with
  | zero => exact ⟨by change -1-b ≤ 0;linarith,zero_le_one⟩
  | succ i ih =>
    rw [trace]
    rcases T.keep_cases i ω with h|h
    · simpa [h] using ih
    simp only [h,mul_one]
    have hg := gain_range k
    have he := abs_le.mp (T.mark_bound i ω)
    have hu : T.mark i ω-T.beta i ω ∈ Set.Icc (-1-b) 1 :=
      ⟨by linarith [he.1,hβ i ω],by linarith [he.2,T.beta_nn i ω]⟩
    exact convex_Icc (-1-b) (1:ℝ) ih hu (sub_nonneg.mpr hg.2.le) hg.1.le
      (sub_add_cancel _ _)

theorem trace_seen (k i : ℕ) : Measurable[F i] (T.trace k i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    rw [trace]
    have hh := measurable_const.mul (T.completion i) (f:=fun _ => gain k)
    exact ((measurable_const.sub hh).mul (ih.mono (F.mono (Nat.le_succ i)) le_rfl)).add
      (hh.mul ((T.observed i).sub (T.beta_seen i)))

theorem signed_priority {K : ℕ} (C : ℕ → Set (Fin K → ℝ)) (hC : ∀ i, MeasurableSet (C i)) (i : ℕ) :
    MeasurableSet[F i] {ω | (fun k : Fin K => T.trace k i ω) ∈ C i} :=
  by
    letI : MeasurableSpace Ω := F i
    have hh : Measurable[F i] (fun ω (k : Fin K) => T.trace k i ω) :=
      measurable_pi_iff.mpr fun k => T.trace_seen k.val i
    exact hh (hC i)

def afm (Y₀ Y₁ : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, T.keep i ω * ((1-Y₀ i ω)-(1-Y₁ i ω)-b)

theorem same_increment (u v b κ : ℝ) :
    (1-u)-(1-v)-κ = v-u-b ↔ κ = b := by constructor <;> intro h <;> linarith

theorem paired {Y₀ Y₁ : ℕ → Ω → ℝ} {b τ : ℝ} (hτ : 0 < τ)
    (hy : ∀ i ω, T.keep i ω = 1 → T.mark i ω = Y₁ i ω-Y₀ i ω)
    (hb : ∀ i ω, T.keep i ω = 1 → T.beta i ω = b)
    (n : ℕ) (ω : Ω) :
    T.afm Y₀ Y₁ b n ω = T.total n ω ∧
    formula τ (T.count n ω) (T.afm Y₀ Y₁ b n ω) = T.mix (half τ) n ω := by
  suffices hh : T.afm Y₀ Y₁ b n ω = T.total n ω from
    ⟨hh,by rw [hh,T.mix_formula hτ]⟩
  apply sum_congr rfl
  intro i _
  rcases T.keep_cases i ω with h|h
  · simp [h]
  rw [hy i ω h,hb i ω h,(same_increment _ _ _ _).mpr rfl]


def book (D : Finset ℝ) (k : ℕ) : ℕ → Finset (ℝ × ℝ)
  | 0 => {(0,0)}
  | n+1 => ((book D k n) ×ˢ D).image fun ⟨⟨s,v⟩,x⟩ =>
      (s+x,(1-gain k)*v+gain k*x)

theorem at_count (D : Finset ℝ) (hd : ∀ i ω, T.keep i ω = 1 →
    T.mark i ω-T.beta i ω ∈ D) (k i : ℕ) (ω : Ω) :
    ∃ n : ℕ, T.count i ω = n ∧ (T.total i ω,T.trace k i ω) ∈ book D k n := by
  induction i with
  | zero => exact ⟨0,by simp [count,retained,total,trace,book]⟩
  | succ i ih =>
    obtain ⟨n,hn,hh⟩ := ih
    rcases T.keep_cases i ω with he|he
    · exact ⟨n,by simpa [count,retained,sum_range_succ,he] using hn,
        by simpa [total,sum_range_succ,he,trace] using hh⟩
    refine ⟨n+1,by simpa [count,retained,sum_range_succ,he] using hn,?_⟩
    rw [book]
    apply mem_image.mpr
    refine ⟨((T.total i ω,T.trace k i ω),T.mark i ω-T.beta i ω),mem_product.mpr ⟨hh,hd i ω he⟩,?_⟩
    simp [trace,total,sum_range_succ,he]

theorem finite_memory (D : Finset ℝ) (hd : ∀ i ω, T.keep i ω = 1 →
    T.mark i ω-T.beta i ω ∈ D) (k N : ℕ) :
    ∃ U : Finset (ℝ × ℝ), ∀ i ω, T.count i ω ≤ N →
      (T.total i ω,T.trace k i ω) ∈ U := by
  refine ⟨(range (N+1)).biUnion (book D k),fun i ω hi => ?_⟩
  obtain ⟨n,hn,hh⟩ := T.at_count D hd k i ω
  rw [hn] at hi
  exact mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hi)),hh⟩

variable [IsProbabilityMeasure μ]

theorem targeted {K : ℕ} (C : ℕ → Set (Fin K → ℝ)) (hC : ∀ i, MeasurableSet (C i))
    (h : ∀ i, ∀ᵐ ω ∂μ, (fun k : Fin K => T.trace k i ω) ∈ C i →
      T.keep i ω = 1 → T.mean i ω ≤ T.beta i ω)
    {τ : ℝ} (hτ : 0 < τ) (ha : 0 < α) :
    let U := T.route (fun i => {ω | (fun k : Fin K => T.trace k i ω) ∈ C i})
      (T.signed_priority C hC)
    μ.real {ω | ∃ n, 1/α ≤ U.mix (half τ) n ω} ≤ α := by
  letI := half_probability hτ
  exact mix_crossing _ _ (T.null_route _ _ h) (half_nn τ) ha

theorem lifetime (U : ℕ → Assay μ F) (R : ℕ → Set Ω) (τ a : ℕ → ℝ)
    (ht : ∀ i, 0 < τ i) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, (U i).Null)
    (hr : ∀ i, R i ⊆ {ω | ∃ n, 1/a i ≤ (U i).mix (half (τ i)) n ω})
    (hb : ∀ n, ∑ i ∈ range n, a i ≤ α) : μ.real (⋃ i, R i) ≤ α := by
  refine spending R a (fun i => ?_) hb
  letI := half_probability (ht i)
  exact (measureReal_mono (hr i)).trans ((U i).mix_crossing _ (hu i) (half_nn _) (ha i))


end Assay
end RenewableSelfRevision.Response

