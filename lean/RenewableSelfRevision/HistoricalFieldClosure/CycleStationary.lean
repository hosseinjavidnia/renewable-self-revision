import RenewableSelfRevision.HistoricalFieldClosure.CycleSkeleton

/-! Unique continuous-time stationary law and geometric bounds, from the primitive
mode, drift and gate hypotheses alone. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

def Stationary (π₀ : Measure (E ι)) := ∀ t : ℝ, 0 ≤ t → ∀ f, Test f →
  (∫ x, eval m c G hr t f x ∂π₀) = ∫ y, f y ∂π₀

theorem stationary_of_limit {S : Skeleton (E ι)} (hS : ∀ n : ℕ, S.P n = P m c G hr n)
    {π₀ : Measure (E ι)} (hl : S.Limit π₀) : Stationary m c G hr π₀ := by
  intro t ht f hf
  let x := embed 0 (0:ι → ℝ)
  refine hl.commuting x (eval m c G hr t) (fun _ hg => test m c G hr hg t) ?_
    (P m c G hr t x) (fun _ _ => rfl) hf
  intro g hg n z
  have he (φ : E ι → ℝ) : S.eval n φ = eval m c G hr n φ := by
    funext y
    rw [Skeleton.eval,hS n]
    rfl
  rw [he,he,← semigroup m c G hr (Nat.cast_nonneg n) ht z (hg.int _),
    ← semigroup m c G hr ht (Nat.cast_nonneg n) z (hg.int _),add_comm]

theorem stationary [Nonempty ι] (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z)
    {a B : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) :
    ∃ (π₀ : Measure (E ι)) (δ ρ : ℝ), IsProbabilityMeasure π₀ ∧ Stationary m c G hr π₀ ∧
      Integrable V π₀ ∧ (∫ x, V x ∂π₀) ≤ K m a B ∧
      (∀ ν, IsProbabilityMeasure ν → Stationary m c G hr ν → ν = π₀) ∧
      0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ z f, Test f → ∀ n : ℕ,
      |eval m c G hr n f z - (∫ y, f y ∂π₀)| ≤ ρ^n / 2 * (2 + δ*(2*V z + K m a B)) := by
  obtain ⟨S,hV,hK,hS⟩ := skeleton m c G hr hG hg ha hm hb hc
  obtain ⟨δ,ρ,π₀,hgeo,hπ₀,hl,_,hi,hb',hu,hq⟩ := S.conclusion (embed 0 (0:ι → ℝ))
  rw [hV] at hi
  rw [hV,hK] at hb'
  refine ⟨π₀,δ,ρ,hπ₀,stationary_of_limit m c G hr hS hl,hi,hb',?_,
    hgeo.1,hgeo.2,hgeo.3,?_⟩
  · intro ν hn hs
    refine hu _ hn ?_
    intro f hf
    simp only [Skeleton.eval,hS]
    exact hs _ (Nat.cast_nonneg 1) f hf
  intro z f hf n
  have hh := hq z f hf n
  rw [hV,hK,Skeleton.eval,hS] at hh
  exact hh

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
