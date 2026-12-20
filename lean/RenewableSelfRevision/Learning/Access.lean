import RenewableSelfRevision.Learning.Precision
import RenewableSelfRevision.Learning.Support
import RenewableSelfRevision.Learning.Priority

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
  {I : Type*} [Fintype I]

def allMisses (T : I → Trials μ F) (δ : I → ℝ) :=
  ⋃ i, ⋃ j, missed (T i) (δ i) j

theorem simultaneous (T : I → Trials μ F) {δ : I → ℝ}
    (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1) :
    μ.real (allMisses T δ) ≤ ∑ i, δ i :=
  (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => coverage (T i) (hd i) (hu i))

omit [IsProbabilityMeasure μ] [Fintype I] in
theorem accurate_when_reached (T : I → Trials μ F) (δ : I → ℝ)
    (n : ℕ) (hn : 0 < n) (ω : Ω) (hω : ω ∉ allMisses T δ)
    (i : I) (k : ℕ) (hk : retained (T i) k ω = n) :
    |rawScore (T i) k ω / n - meanScore (T i) k ω / n| < radius (δ i) n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, ← score_eq, abs_div, abs_of_pos hp, div_lt_iff₀ hp, mul_comm]
  by_contra! h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ] at h hk
  exact hω (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j,k,hk,h⟩⟩)

def shortCounts (T : I → Trials μ F) (n : ℕ) : Set Ω :=
  {ω | ∃ i, ¬∃ k, retained (T i) k ω = n}

/-- All requested precisions can be achieved together with positive potential
probability if the total shortage budget stays below the available slack. -/
theorem joint_potential (T : I → Trials μ F) {δ : I → ℝ}
    (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1) (n : ℕ) (hn : 0 < n)
    (hs : μ.real (shortCounts T n) + ∑ i, δ i < 1)
    (G : Set Ω)
    (hg : ∀ ω, (∀ i, ∃ k, retained (T i) k ω = n ∧
      |rawScore (T i) k ω / n - meanScore (T i) k ω / n| < radius (δ i) n) → ω ∈ G) :
    0 < μ G := by
  have he : univ ⊆ G ∪ (shortCounts T n ∪ allMisses T δ) := by
    intro ω _
    by_cases h : ω ∈ shortCounts T n ∪ allMisses T δ
    · exact Or.inr h
    left
    apply hg
    intro i
    have hi : ∃ k, retained (T i) k ω = n := by
      exact Classical.byContradiction fun hh => h (Or.inl ⟨i,hh⟩)
    obtain ⟨k,hk⟩ := hi
    exact ⟨k,hk,accurate_when_reached T δ n hn ω (fun hω => h (Or.inr hω)) i k hk⟩
  have h1 := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at h1
  have h2 := (measureReal_union_le (μ := μ) (shortCounts T n) (allMisses T δ)).trans
    (add_le_add le_rfl (simultaneous T hd hu))
  apply pos_iff_ne_zero.mpr
  intro h
  have hz : μ.real G = 0 := (measureReal_eq_zero_iff).mpr h
  linarith

theorem required_count {δ ε : I → ℝ} (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1)
    (he : ∀ i, 0 < ε i) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, 2 * radius (δ i) n < ε i := by
  have hs : ∀ i, ∀ᶠ n : ℕ in atTop, 2 * radius (δ i) n < ε i := by
    intro i
    exact ((radius_tends (hd i) (hu i)).const_mul 2).eventually
      (gt_mem_nhds (by simpa using he i))
  exact ((eventually_gt_atTop 0).and (eventually_all.mpr hs)).exists

/-- In a permanently latched two-cell selector the unobserved cell keeps its
entire physical range under the prescribed outward propagation. -/
theorem inaccessible_width (which : Bool) (L U : Bool → ℝ)
    (h : ∀ x ∈ Icc (1/4:ℝ) (3/4), x ∈ Icc (L (!which)) (U (!which))) :
    ¬∀ i, U i - L i < 1/10 := by
  intro he
  have hlo := (h (1/4) (by norm_num)).1
  have hhi := (h (3/4) (by norm_num)).2
  linarith [he (!which)]

theorem positive_margins_empty_intersection :
    0 < liveCoin {true} ∧ 0 < liveCoin {false} ∧ liveCoin ({true} ∩ {false}) = 0 := by
  have h : ∀ b : Bool, 0 < liveCoin {b} := by
    intro b
    apply pos_iff_ne_zero.mpr
    intro hh
    have hz : liveCoin.real {b} = 0 := (measureReal_eq_zero_iff).mpr hh
    linarith [live_coin_mass b]
  have he : ({true} : Set Bool) ∩ {false} = ∅ := by ext b; cases b <;> simp
  exact ⟨h true, h false, by rw [he,measure_empty]⟩

theorem repeated_bit (b : Bool) {n : ℕ} (hn : 0 < n) :
    |(∑ _i ∈ Finset.range n, if b then (1:ℝ) else 0) / n - 1/2| = 1/2 := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  cases b <;> norm_num [Finset.sum_const, nsmul_eq_mul, hp]



theorem funded_accuracy {X : Type*} [MeasurableSpace X] {H D G : Set X} {r t : X → Ω}
    {l : List (Kernel X X)} {p : List (Kernel Ω Ω)} {A : Set Ω}
    {ρ : Measure X} {ν : Measure Ω}
    (T : I → Trials μ F) {δ : I → ℝ} (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1)
    (n : ℕ) (hn : 0 < n) (hs : μ.real (shortCounts T n) + ∑ i, δ i < 1)
    (hg : ∀ ω, (∀ i, ∃ k, retained (T i) k ω = n ∧
      |rawScore (T i) k ω / n - meanScore (T i) k ω / n| < radius (δ i) n) → ω ∈ A)
    (hlaw : forward p ν = μ)
    (hl : Supports H r l p D t) (hA : MeasurableSet A) (hG : MeasurableSet G)
    (hend : D ∩ t ⁻¹' A ⊆ G)
    (hinit : ∀ B : Set Ω, MeasurableSet B → 0 < ν B → 0 < ρ (H ∩ r ⁻¹' B)) :
    0 < forward l ρ G :=
  lift_funded hl hA hG hend hinit (by rw [hlaw]; exact joint_potential T hd hu n hn hs A hg)

omit [Fintype I] in
theorem propagated_precision {V : Type*} [PseudoMetricSpace V] {x : V} [Finite I]
    (f : I → V → ℝ) (hf : ∀ i, ContinuousAt (f i) x) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → ∀ i, |f i y - f i x| < ε := by
  have hc : ∀ᶠ y in 𝓝 x, ∀ i, |f i y - f i x| < ε := eventually_all.mpr fun i => by
    simpa [Metric.mem_ball, Real.dist_eq] using (hf i) (Metric.ball_mem_nhds _ he)
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhds_iff.mp hc
  exact ⟨r, hr, fun _ hy => hm hy⟩


end RenewableSelfRevision.Learning
