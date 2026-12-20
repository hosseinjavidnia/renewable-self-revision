import RenewableSelfRevision.HistoricalFamilyAudit.Budget
import RenewableSelfRevision.HistoricalFamilyAudit.Conflict
import RenewableSelfRevision.HistoricalFamilyAudit.Cover
import RenewableSelfRevision.HistoricalFamilyAudit.Derivative
import RenewableSelfRevision.HistoricalFamilyAudit.Embedded
import RenewableSelfRevision.HistoricalFamilyAudit.Environment
import RenewableSelfRevision.HistoricalFamilyAudit.Ledger
import RenewableSelfRevision.HistoricalFamilyAudit.Occupation
import RenewableSelfRevision.HistoricalFamilyAudit.Path

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace Balance
variable {I J Z : Type*} (p : Balance I J) (s : Supply I J)

/-- Every prefix length of a single successful alternation incurs each debit.
The same initial implementation supports all the prefixes. -/
theorem arbitrary [DecidableEq Z] [Nontrivial Z] (c : Z) (hp : p.startup)
    (hs : p.renewable s) :
    ∃ z : ℕ → Z, z 0=c ∧ p.viable s z ∧ ∀ j n,
      (∑ k ∈ Finset.range n,gate z (p.r j) k) = n*p.r j := by
  obtain ⟨y,hy⟩ := exists_ne c
  obtain ⟨z,hz,ha⟩ := alternate hy.symm
  exact ⟨z,hz,p.sufficient s hp hs z,fun j n => by simp [gate,ha]⟩

theorem finite_failure [DecidableEq Z] [Nontrivial Z] (c : Z)
    (h : ¬(p.startup ∧ p.renewable s)) :
    ∃ z : ℕ → Z,z 0=c ∧ (∀ n,z (n+1) ≠ z n) ∧ ∃ n k,k < p.H ∧
      ¬(p.μ < p.work s z n k ∧ (∀ i,0 < p.maintenance s n k i) ∧
        ∀ j,0 ≤ p.revision s z n k j) := by
  obtain ⟨y,hy⟩ := exists_ne c
  obtain ⟨z,hz,ha⟩ := alternate hy.symm
  refine ⟨z,hz,ha,?_⟩
  by_contra he
  apply h
  apply p.necessary s ha
  exact fun n k hk => by_contra fun hn => he ⟨n,k,hk,hn⟩

/-- Monotonicity alone gives neither attainment nor a positive minimum. -/
theorem open_edge :
    let supply := fun r : ℝ => if 0 < r then (1:ℝ) else 0
    Monotone supply ∧ ¬∃ r,IsLeast {x | 1 ≤ supply x} r := by
  intro f
  constructor
  · intro x y h
    unfold f
    split_ifs <;> linarith
  · rintro ⟨r,h,hmin⟩
    have hu : 0 < r := by
      change 1 ≤ f r at h
      unfold f at h
      split at h <;> linarith
    have hh : r/2 ∈ {x | 1 ≤ f x} := by
      change 1 ≤ f (r/2)
      simp [f,hu]
    linarith [hmin hh]
end Balance

/-- Positive probability of a measurable set of passive starts supporting
one cofinal physical ray. A failed certificate has no converse here. -/
theorem establishment {Ω Θ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {β g δ s : ℝ} (f : Race β δ) (r : Race g δ)
    {t : Tape μ f.wins r.wins s} (d : Branch t)
    (H : Set Θ) (hH : MeasurableSet H) (hpos : 0 < ν.real H)
    (Y : Θ → Ω) (hY : Measurable Y)
    (restart : (ν.restrict H).map Y = ν H • μ)
    (initial : Θ → V) (E : Θ → V → Ω → Prop) (R : Θ → V → V → Prop)
    (index : Θ → V → ℕ) (time population rate : Θ → ℕ → ℝ)
    {M L : ℝ} (hm : 0 < M) (hl : 0 < L)
    (X : ℕ → Θ → ℝ) (hX : iIndepFun X ν) (hc : ∀ i, Measurable (X i))
    (hlaw : ∀ i, ν.map (X i) = expMeasure 1)
    (coupled : ∀ᵐ θ ∂ν, θ ∈ H → E θ (initial θ) (Y θ) ∧
      (∀ x y, E θ x y → ∀ z ∈ d.children y, ∃ u, R θ x u ∧ E θ u z) ∧
      (∀ x y,R θ x y → index θ x < index θ y) ∧
      (∀ z : ℕ → V, z 0=initial θ → (∀ n,R θ (z n) (z (n+1))) →
        Clock.InfiniteRun M L (fun i => X i θ) (time θ) (population θ) (rate θ)))
    (supercritical : 1 < value β g δ s) :
    Family.mean μ (t.count true) = value β g δ s ∧
      ∃ B,MeasurableSet B ∧ 0 < ν.real B ∧
      ν.real B = ν.real H * survival (chance β δ) (chance g δ) s ∧
      ∀ᵐ θ ∂ν, θ ∈ B → ∃ z : ℕ → V,z 0=initial θ ∧ (∀ n,R θ (z n) (z (n+1))) ∧
        Tendsto (time θ ∘ index θ ∘ z) atTop atTop := by
  obtain ⟨he,hp⟩ := fuel f r d
  obtain ⟨B,hB,hb,hr⟩ := d.timed H hH Y hY restart initial E R index time population rate
    hm hl X hX hc hlaw coupled
  refine ⟨he,B,hB,hb.symm ▸ mul_pos hpos (hp.mpr supercritical),?_,hr⟩
  rw [hb,d.survives]
  simp only [f.chance,r.chance,survival,chance]

end RenewableSelfRevision.HistoricalFamilyAudit
