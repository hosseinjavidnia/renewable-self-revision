import RenewableSelfRevision.EntranceAudit.Dirichlet
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Window
variable {Ω : Type*} {𝓕 : Window Ω} {τ σ : Ω → ℝ≥0∞} {A B : Set Ω}

def plus (τ : Ω → ℝ≥0∞) (d : ℝ) (w : Ω) := τ w + ENNReal.ofReal d

theorem Down.plus_time (h : 𝓕.Down τ) (d : ℝ) : 𝓕.Down (plus τ d) := by
  intro t ht
  letI := 𝓕.F t
  have he : {w | plus τ d w ≤ ENNReal.ofReal t} =
      {w | clip τ t w + ENNReal.ofReal d ≤ ENNReal.ofReal t} := by
    ext w
    simp only [mem_setOf_eq,plus,clip]
    split
    · rfl
    rename_i hh
    exact iff_of_false (fun h => hh (le_self_add.trans h)) (by simp)
  rw [he]
  exact measurableSet_le ((h.clip_seen ht).add measurable_const) measurable_const

theorem Known.later (h : 𝓕.Known τ A) (hs : 𝓕.Down σ) (hl : τ ≤ σ) :
    𝓕.Known σ A := by
  intro t ht
  letI := 𝓕.F t
  refine ((hs t ht).inter (h t ht)).congr ?_
  ext w
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hl w).trans h.1,h.2⟩⟩

theorem Known.inter (h : 𝓕.Known τ A) (g : 𝓕.Known τ B) : 𝓕.Known τ (A ∩ B) := by
  intro t ht
  letI := 𝓕.F t
  refine ((h t ht).inter (g t ht)).congr ?_
  ext w
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem Known.compl (h : 𝓕.Known τ A) (ht : 𝓕.Down τ) : 𝓕.Known τ Aᶜ := by
  intro t hn
  letI := 𝓕.F t
  refine ((ht t hn).diff (h t hn)).congr ?_
  ext w
  exact ⟨fun h => ⟨h.1,fun h' => h.2 ⟨h.1,h'⟩⟩,fun h => ⟨h.1,fun h' => h.2 h'.2⟩⟩

theorem Down.finite (h : 𝓕.Down τ) : 𝓕.Known τ {w | τ w ≠ ⊤} := by
  intro t hn
  letI := 𝓕.F t
  refine (h t hn).congr ?_
  ext w
  exact ⟨fun h => ⟨h,ne_top_of_le_ne_top ENNReal.ofReal_ne_top h⟩,fun h => h.1⟩

theorem Down.univ (h : 𝓕.Down τ) : 𝓕.Known τ univ := by
  intro t hn
  simpa using h t hn

def compatible [MeasurableSpace Ω] (𝓕 : Window Ω) (μ : Measure Ω) :=
  ∀ t, 0 ≤ t → ∀ A : Set Ω, MeasurableSet[𝓕.F t] A → NullMeasurableSet A μ

theorem Known.seen [MeasurableSpace Ω] {μ : Measure Ω} (h : 𝓕.Known τ A)
    (hc : 𝓕.compatible μ) (ha : ∀ w ∈ A, τ w ≠ ⊤) : NullMeasurableSet A μ := by
  have he : A = ⋃ n : ℕ, {w | τ w ≤ ENNReal.ofReal n ∧ w ∈ A} := by
    ext w
    rw [mem_iUnion]
    refine ⟨fun hw => ?_,fun ⟨_,h⟩ => h.2⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (τ w).toReal
    exact ⟨n,(ENNReal.le_ofReal_iff_toReal_le (ha w hw) (Nat.cast_nonneg _)).mpr hn,hw⟩
  rw [he]
  exact NullMeasurableSet.iUnion fun n =>
    hc n (Nat.cast_nonneg _) _ (h n (Nat.cast_nonneg _))
end Window
end RenewableSelfRevision.EntranceAudit
