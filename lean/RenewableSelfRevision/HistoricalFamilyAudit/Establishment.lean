import RenewableSelfRevision.HistoricalFamilyAudit.Survival
import RenewableSelfRevision.HistoricalFamilyAudit.Construction
import RenewableSelfRevision.HistoricalFamilyAudit.Physical

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped ENNReal Classical
variable {Ω Θ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {β g δ a b s : ℝ}

def value (β g δ s : ℝ) := s*β*(g+δ)/(δ*(β+g+δ))

theorem fuel (f : Race β δ) (r : Race g δ)
    {t : Tape μ f.wins r.wins s} (d : Branch t) :
    Family.mean μ (t.count true) = value β g δ s ∧
    (0 < μ.real d.ray ↔ 1 < value β g δ s) := by
  have he : f.wins*s/(1-f.wins*r.wins) = value β g δ s := by
    rw [f.chance,r.chance]
    exact HistoricalFormation.Family.meanFormula f.selected r.selected f.loss s
  rw [d.criterion,(t.mean true).2]
  exact ⟨he,by rw [he]⟩

namespace Branch
variable {t : Tape μ a b s} (d : Branch t)

omit [IsProbabilityMeasure μ] in
/-- E relates a physical vertex and a retained vertex. The relation
may distinguish physical vertices even when their future records coincide. -/
theorem lift {w : Ω} (hr : w ∈ d.ray) (v : V)
    (E : V → Ω → Prop) (R : V → V → Prop)
    (root : E v w)
    (child : ∀ x y, E x y → ∀ z ∈ d.children y, ∃ u, R x u ∧ E u z) :
    ∃ z : ℕ → V,z 0=v ∧ ∀ n,R (z n) (z (n+1)) := by
  obtain ⟨z,hz,hc⟩ := hr
  let A (n : ℕ) := {y : V // E y (z n)}
  have next (n : ℕ) (u : A n) : ∃ q : A (n+1),R u.val q.val := by
    obtain ⟨x,hx,he⟩ := child u.val (z n) u.property _ (hc n)
    exact ⟨⟨x,he⟩,hx⟩
  let path : ∀ n,A n := Nat.rec (motive:=A) ⟨v,by rw [hz]; exact root⟩
    (fun n y => (next n y).choose)
  exact ⟨fun n => (path n).val,rfl,fun n => (next n (path n)).choose_spec⟩

omit [IsProbabilityMeasure μ] in
/-- At first qualification, the selected descendant draw has the fresh law μ.
No independence from the starting regime is required beyond this common
retained law. The lifting property is only needed on successful histories. -/
theorem passive (H : Set Θ) (Y : Θ → Ω) (hY : Measurable Y)
    (restart : (ν.restrict H).map Y = ν H • μ)
    (initial : Θ → V) (E : Θ → V → Ω → Prop) (R : Θ → V → V → Prop)
    (coupled : ∀ᵐ θ ∂ν, θ ∈ H → E θ (initial θ) (Y θ) ∧
      ∀ x y, E θ x y → ∀ z ∈ d.children y, ∃ u, R θ x u ∧ E θ u z) :
    ν.real H * μ.real d.ray ≤
      ν.real {θ | ∃ z : ℕ → V,z 0=initial θ ∧ ∀ n,R θ (z n) (z (n+1))} := by
  have he : ν.real (Y ⁻¹' d.ray ∩ H) = ν.real H * μ.real d.ray := by
    rw [measureReal_def,← Measure.restrict_apply (hY d.measurable_ray),
      ← Measure.map_apply hY d.measurable_ray,restart,Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_mul]
    rfl
  rw [←he,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  apply measure_mono_ae
  filter_upwards [coupled] with θ h hθ
  exact d.lift hθ.1 (initial θ) (E θ) (R θ) (h hθ.2).1 (h hθ.2).2

omit [IsProbabilityMeasure μ] in
/-- A measurable witness of survival with actual production times cofinal
in the real line. All subsequences are covered on the same full-measure set. -/
theorem timed (H : Set Θ) (hH : MeasurableSet H)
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
        Clock.InfiniteRun M L (fun i => X i θ) (time θ) (population θ) (rate θ))) :
    ∃ B,MeasurableSet B ∧ ν.real B = ν.real H * μ.real d.ray ∧
      ∀ᵐ θ ∂ν, θ ∈ B → ∃ z : ℕ → V,z 0=initial θ ∧ (∀ n,R θ (z n) (z (n+1))) ∧
        Tendsto (time θ ∘ index θ ∘ z) atTop atTop := by
  refine ⟨Y ⁻¹' d.ray ∩ H, (hY d.measurable_ray).inter hH,?_,?_⟩
  · rw [measureReal_def,← Measure.restrict_apply (hY d.measurable_ray),
      ← Measure.map_apply hY d.measurable_ray,restart,Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_mul]
    rfl
  · have hx := Clock.no_accumulation hm hl hX hc hlaw
      (fun i => Clock.support _ (hc i) (hlaw i))
    filter_upwards [coupled,hx] with θ h hθ hb
    obtain ⟨hr,hd,hi,hp⟩ := h hb.2
    obtain ⟨z,hz,hz'⟩ := d.lift hb.1 (initial θ) (E θ) (R θ) hr hd
    exact ⟨z,hz,hz',hθ _ _ _ (hp z hz hz') (index θ ∘ z)
      (strictMono_nat_of_lt_succ (fun i => hi _ _ (hz' i)))⟩

end Branch
end RenewableSelfRevision.HistoricalFamilyAudit
