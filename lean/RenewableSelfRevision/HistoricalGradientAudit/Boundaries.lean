import RenewableSelfRevision.HistoricalGradientAudit.Deployment
import RenewableSelfRevision.HistoricalGradientAudit.Examples
import RenewableSelfRevision.HistoricalGradientAudit.Resolution

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

theorem History.summable (h : History F S) (hh : Bounded μ F S a)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    max 0 (1-∑' i, a i) ≤ μ.real (⋂ n, S n) :=
  h.allocated hh ha (fun _ => hs.sum_le_tsum _ (fun i _ => ha i))

theorem singleRisk {D : Type*} [Fintype D] (g : Module.Dual ℝ (V D)) :
    Module.finrank ℝ (Submodule.span ℝ ({g} : Set (Module.Dual ℝ (V D)))) ≤ 1 := by
  classical
  simpa only [Set.toFinset_singleton,Finset.card_singleton] using finrank_span_le_card
    (R:=ℝ) ({g} : Set (Module.Dual ℝ (V D)))

theorem residualBias {R L h γ s v : ℝ} (hr : 0 < R) (hs : 0 < s) (hv : 0 ≤ v)
    (hg : 0 < γ - s*(L*h/2+v)*R - L*R^2/2) :
    0 < (γ-L*R^2/2)/(R*s)-L*h/2 :=
  hv.trans_lt ((amplitude hr hs rfl).mp hg)

theorem tiedCharge {L G δ : ℝ} :
    2*δ*G*√1+L/2*G^2*1 = 2*δ*G+L/2*G^2 := by simp

theorem unitFraction :
    ∃ g : V Bool, g ≠ 0 ∧ retainedFraction (gate Examples.J 0) g = 1 := by
  let g := EuclideanSpace.single true (1:ℝ)
  have he : ‖g‖ = 1 := by simp [g]
  have hg := norm_pos_iff.mp (by rw [he]; norm_num : 0 < ‖g‖)
  have hh : gate Examples.J 0 g = g := (Examples.nonlinearMove one_ne_zero).2.2.1
  exact ⟨g,hg,by simp [retainedFraction,hg,hh,he]⟩

theorem gateRemovesActive {u : V Bool} (hu : Examples.J u ≠ 0) :
    gate Examples.J 0 u ≠ u := fun h => hu ((trueFixed _ _).mp h)

theorem exactOrigin {D : Type*} [Fintype D] (Q : V D →L[ℝ] V D) :
    Q 0 = 0 ∧ retainedFraction Q 0 = 0 := by simp [retainedFraction]

theorem finiteWindow {R L M e δ ξ η x : ℝ} (h : |x| ≤ 2*(δ+ξ)*R+M*η+L/2*(R+η)^2)
    (he : 2*(δ+ξ)*R+M*η+L/2*(R+η)^2 < e) : 0 < e+x :=
  by linarith [(abs_le.mp h).1]

end RenewableSelfRevision.HistoricalGradientAudit
