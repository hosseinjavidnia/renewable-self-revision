import RenewableSelfRevision.HistoricalFormation.Detect
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open RenewableSelfRevision.Learning RenewableSelfRevision.HistoricalFormation
open scoped ENNReal NNReal
variable {Ω I : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}

theorem orthogonalNoise {m' : MeasurableSpace Ω} (hle : m' ≤ m)
    {z : Ω → ℝ} (hi : Integrable z μ) (hc : μ[z | m'] =ᵐ[μ] 0)
    {A : Set Ω} (hA : MeasurableSet[m'] A)
    {H : Ω → ℝ} (hH : Measurable[m'] H) (hB : ∃ B, ∀ ω, |H ω| ≤ B) :
    ∫ ω in A, H ω * z ω ∂μ = 0 := by
  have hb : Integrable (H*z) μ := hi.bdd_mul
    (hH.mono hle le_rfl).aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hB)
  have he : μ[H*z|m'] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hH.stronglyMeasurable hb hi).trans ?_
    filter_upwards [hc] with ω hw
    simp [hw]
  change ∫ ω in A, (H*z) ω ∂μ = 0
  rw [← setIntegral_condExp hle hb hA]
  exact (integral_congr_ae (ae_restrict_of_ae he)).trans (by simp)

variable {n : ℕ} {σ b α : ℝ} {ξ : ℕ → Ω → ℝ}

/-- Only the first n observations need satisfy the hypotheses. -/
structure Centered (μ : Measure Ω) (F : Filtration ℕ m) (n : ℕ) (σ : ℝ)
    (ξ : ℕ → Ω → ℝ) : Prop where
  observed : ∀ i < n, Measurable[F (i+1)] (ξ i)
  bounded : ∀ i < n, ∀ ω, |ξ i ω| ≤ σ
  centered : ∀ i < n, μ[ξ i | F i] =ᵐ[μ] 0

def trial (h : Centered μ F n σ ξ) (hs : 0 ≤ σ) : Trials μ F where
  mark := fun i ω => if i < n then ξ i ω/σ else 0
  mean := fun _ _ => 0
  keep := fun _ _ => 1
  mark_bound := by
    intro i ω
    split_ifs with hi
    · rcases hs.eq_or_lt with h0|hp
      · simp [← h0]
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      exact h.bounded i hi ω
    simp
  mean_bound := fun _ _ => by simp
  keep_cases := fun _ _ => Or.inr rfl
  observed := by
    intro i
    by_cases hi : i < n
    · simp only [if_pos hi]
      exact (h.observed i hi).div_const _
    simp [hi]
  expected := fun _ => measurable_const
  completion := fun _ => measurable_const
  centered := by
    intro i A hA H hH hB
    by_cases hi : i < n
    · have hmeas : Measurable (ξ i) := (h.observed i hi).mono (F.le _) le_rfl
      have hb : Integrable (ξ i) μ := Integrable.of_bound hmeas.aestronglyMeasurable σ
        (ae_of_all μ fun ω => by simpa [Real.norm_eq_abs] using h.bounded i hi ω)
      have hz := orthogonalNoise (F.le i) hb (h.centered i hi) hA hH hB
      simp only [if_pos hi,sub_zero,one_mul,← mul_div_assoc]
      rw [integral_div,hz,zero_div]
    simp [hi]

theorem reads (h : Centered μ F n σ ξ) (hs : 0 ≤ σ) (ω : Ω) :
    retained (trial h hs) n ω = n ∧
    σ * centeredScore (trial h hs) n ω = ∑ i ∈ range n, ξ i ω := by
  constructor
  · simp [retained,trial]
  unfold centeredScore
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [increment,trial,if_pos (mem_range.mp hi),sub_zero,one_mul]
  rcases hs.eq_or_lt with h0|hp
  · have hi' := h.bounded i (mem_range.mp hi) ω
    rw [← h0,abs_nonpos_iff] at hi'
    simp [hi']
  field_simp

theorem errorOn {estimate actual : ℝ} {β : ℕ → ℝ}
    (hn : 0 < (n:ℝ)) (h : Centered μ F n σ ξ) (hs : 0 ≤ σ)
    (ω : Ω) (hb : ∀ i < n, |β i| ≤ b)
    (hx : estimate = (∑ i ∈ range n, (actual + β i + ξ i ω))/n)
    {r : ℝ} (hω : ω ∉ outside (trial h hs) n r) :
    |estimate - actual| ≤ b + σ*r := by
  have hscore : |centeredScore (trial h hs) n ω| ≤ n*r :=
    le_of_not_ge (fun hh => hω ⟨n,(reads h hs ω).1,hh⟩)
  have hβ : |∑ i ∈ range n, β i| ≤ n*b := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s:=range n) (fun i hi => hb i (mem_range.mp hi))
  have he : |estimate-actual-σ*centeredScore (trial h hs) n ω/(n*1)| ≤ b := by
    rw [hx, sum_add_distrib, sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
      (reads h hs ω).2, mul_one]
    rw [show (n*actual + ∑ i ∈ range n, β i + ∑ i ∈ range n, ξ i ω)/n - actual -
      (∑ i ∈ range n, ξ i ω)/n = (∑ i ∈ range n, β i)/n by field_simp; ring]
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm]
    exact hβ
  simpa using bias hn zero_lt_one hs hscore he

theorem measured [Fintype I] [Nonempty I] {hits : I → ℕ → Ω → ℝ}
    {β : I → ℕ → Ω → ℝ} {t : I → ℝ} {est : I → Ω → ℝ}
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ σ)
    (h : ∀ j, Centered μ F n σ (hits j))
    (hb : ∀ j i, i < n → ∀ ω, |β j i ω| ≤ b)
    (hx : ∀ j ω, est j ω = (∑ i ∈ range n, (t j + β j i ω + hits j i ω))/n) :
    μ.real {ω | ∃ j, b+σ*radius α (Fintype.card I) n < |est j ω - t j|} ≤ α := by
  let T (j : I) := trial (h j) hs
  apply le_trans _ (simultaneous T hn ha)
  refine measureReal_mono ?_
  rintro ω ⟨j,hj⟩
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  by_contra hh
  exact hj.not_ge (errorOn hn (h j) hs ω (fun i hi => hb j i hi ω) (hx j ω) hh)

end RenewableSelfRevision.HistoricalGradientAudit
