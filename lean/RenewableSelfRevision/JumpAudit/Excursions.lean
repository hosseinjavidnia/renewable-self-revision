import RenewableSelfRevision.JumpAudit.Escape
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b d : ℝ}

structure Excursions (μ : Measure Ω) (b d : ℝ) where
  start : ℕ → Set Ω
  win : ℕ → Set Ω
  lose : ℕ → Set Ω
  init : start 0 = univ
  next : ∀ n, start (n+1) = start n \ (win n ∪ lose n)
  active : ∀ n, win n ∪ lose n ⊆ start n
  apart : ∀ n, Disjoint (win n) (lose n)
  win_seen : ∀ n, MeasurableSet (win n)
  lose_seen : ∀ n, MeasurableSet (lose n)
  positive : 0 < b
  success : ∀ n, b*μ.real (start n) ≤ μ.real (win n)
  failure : ∀ n, μ.real (lose n) ≤ d*μ.real (start n)

namespace Excursions
variable (E : Excursions μ b d)

def mass (n : ℕ) := μ.real (E.start n)

theorem one : E.mass 0 = 1 := by simp [mass,E.init]
include E in
theorem le_one : b ≤ 1 := by
  have hh := E.success 0
  simpa [E.init] using hh.trans measureReal_le_one

theorem account (n : ℕ) : μ.real (E.win n) + μ.real (E.lose n) =
    E.mass n - E.mass (n+1) := by
  rw [mass,mass,E.next _, measureReal_diff (E.active n) ((E.win_seen n).union (E.lose_seen n)),
    measureReal_union (E.apart n) (E.lose_seen n)]
  ring

theorem stage (n : ℕ) : E.mass (n+1) ≤ E.mass n * (1-b) := by
  have hh : b*E.mass n ≤ μ.real (E.win n) := E.success n
  nlinarith [E.account n,show 0 ≤ μ.real (E.lose n) from measureReal_nonneg]

theorem total : Summable E.mass ∧ 1 ≤ ∑' n, E.mass n ∧ ∑' n, E.mass n ≤ 1/b := by
  obtain ⟨_,_,hs,hb⟩ := conditionalWindows E.positive E.le_one E.one
    (fun _ => measureReal_nonneg) E.stage
  exact ⟨hs,E.one.ge.trans (hs.le_tsum 0 fun _ _ => measureReal_nonneg),hb⟩

theorem outcomes {A : ℕ → Set Ω} (ha : ∀ i, MeasurableSet (A i))
    (hs : ∀ i, A i ⊆ E.win i ∪ E.lose i) :
    Summable (fun n => μ.real (A n)) ∧ μ.real (⋃ n, A n) = ∑' n, μ.real (A n) := by
  have hd : Antitone E.start := antitone_nat_of_succ_le fun i => by
    rw [E.next]
    exact diff_subset
  have hp (i j : ℕ) (h : i < j) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun w hi hj => ?_
    have hb := hd (show i+1 ≤ j from h) (E.active j (hs j hj))
    rw [E.next] at hb
    exact hb.2 (hs i hi)
  have he : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact hp i j h
    exact (hp j i h).symm
  have hm := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun i => measureReal_mono ((hs i).trans (E.active i))) E.total.1
  refine ⟨hm,?_⟩
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hm
  have heq : ENNReal.ofReal (∑' n, μ.real (A n)) = μ (⋃ n, A n) := by
    rw [hh]
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _), measure_iUnion he ha]
  exact ((congrArg ENNReal.toReal heq).symm.trans
    (ENNReal.toReal_ofReal (tsum_nonneg (fun _ => measureReal_nonneg))))
end Excursions
end RenewableSelfRevision.JumpAudit
