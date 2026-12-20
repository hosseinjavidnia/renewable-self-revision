import RenewableSelfRevision.Counting.Class

/-! Exact distinction between positive and certain continuation. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Renewal Finset
open scoped Classical
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}

theorem supported_eq {u v : S → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, v i ≤ 1) (he : ∑ i, u i * v i = ∑ i, u i) :
    ∀ i, 0 < u i → v i = 1 := by
  intro i hi
  have he' := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ =>
    mul_le_of_le_one_right (hu j) (hv j))).mp he i (mem_univ i)
  exact (mul_left_cancel₀ hi.ne' (he'.trans (mul_one _).symm))

theorem survival_le (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) (x : S) :
    survival K x ≤ 1 :=
  le_of_tendsto' (tail_limit hK hs x) fun _ => tail_anti hK hs x (Nat.zero_le _)

theorem sure_steps (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) :
    stochasticSet K {i | survival K i = 1} := by
  intro i hi
  change survival K i = 1 at hi
  have hu := (survival_harmonic hK hs i).symm.trans hi
  have he := le_antisymm (hs i) (hu.ge.trans (sum_le_sum
    (fun j _ => mul_le_of_le_one_right (hK i j) (survival_le hK hs j))))
  exact ⟨he,supported_eq (hK i) (survival_le hK hs) (hu.trans he.symm)⟩

theorem sure_iff (hμ : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) :
    ∑ i, μ i * survival K i = 1 ↔ ∀ i, reached μ K i → ∑ j, K i j = 1 := by
  constructor
  · rintro he i ⟨a,ha,hi⟩
    have hu := supported_eq hμ (survival_le hK hs) (he.trans hp.symm) a ha
    exact (sure_steps hK hs i (stays (sure_steps hK hs) hu hi)).1
  intro he
  have hu : stochasticSet K {i | reached μ K i} := by
    rintro i ⟨a,ha,hi⟩
    exact ⟨he i ⟨a,ha,hi⟩,fun _ e => ⟨a,ha,hi.tail e⟩⟩
  refine Eq.trans (sum_congr rfl ?_) hp
  intro i _
  rcases (hμ i).eq_or_lt with hz | hi
  · rw [← hz,zero_mul]
  · rw [stochastic_survival hK hs hu i ⟨i,hi,.refl⟩,mul_one]

end RenewableSelfRevision.Counting
