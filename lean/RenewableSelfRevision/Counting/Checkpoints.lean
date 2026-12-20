import RenewableSelfRevision.Counting.Tail

/-! No intervention at a hypothetical checkpoint. To test continuous
availability, use the same event at all times in one inherited history. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (K : ℕ → Kernel S S) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)
variable (D : ℕ → Set S)

def kept : ℕ → Set Ω
  | 0 => X 0 ⁻¹' D 0
  | n+1 => kept n ∩ X (n+1) ⁻¹' D (n+1)

def held (ν : Measure S) : ℕ → Measure S
  | 0 => ν.restrict (D 0)
  | n+1 => (K n ∘ₘ held ν n).restrict (D (n+1))

structure Checked extends Restart μ K X alive where
  region : ∀ i, MeasurableSet (D i)
  past : ∀ (n : ℕ) {A : Set S}, MeasurableSet A →
    μ ((X (n+1) ⁻¹' A) ∩ alive (n+1) ∩ kept X D n) =
    ∫⁻ ω in alive n ∩ kept X D n, K n (X n ω) A ∂μ

namespace Checked
variable {μ K X alive D} (h : Checked μ K X alive D)
include h

theorem states (n : ℕ) :
    (μ.restrict (alive n ∩ kept X D n)).map (X n) = held K D (μ.map (X 0)) n := by
  induction n with
  | zero =>
    ext A hA
    rw [kept,h.start,univ_inter,Measure.map_apply (h.state 0) hA,
      Measure.restrict_apply (h.state 0 hA),held,Measure.restrict_apply hA,
      Measure.map_apply (h.state 0) (hA.inter (h.region 0)),preimage_inter]
  | succ n ih =>
    ext A hA
    rw [held,Measure.restrict_apply hA,Measure.bind_apply (hA.inter (h.region _))
      (K n).measurable.aemeasurable,← ih,lintegral_map ((K n).measurable_coe
        (hA.inter (h.region _))) (h.state n), ← h.past n (hA.inter (h.region _)),
      Measure.map_apply (h.state _) hA,Measure.restrict_apply (h.state _ hA),kept,preimage_inter]
    apply congrArg μ
    ext ω
    simp only [mem_inter_iff]
    tauto

theorem all_dates (n : ℕ) :
    μ (alive n ∩ kept X D n) = held K D (μ.map (X 0)) n univ := by
  rw [← h.states,Measure.map_apply (h.state _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem restricted (n : ℕ) :
    held K D (μ.map (X 0)) n (D n) = held K D (μ.map (X 0)) n univ := by
  cases n <;> rw [held,Measure.restrict_apply (h.region _),
    Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_self]

theorem lower (p : ℕ → ℝ≥0∞) (hp : ∀ i, ∀ s ∈ D i, p i ≤ K i s (D (i+1)))
    (n : ℕ) :
    (∏ i ∈ Finset.range n, p i) * μ (X 0 ⁻¹' D 0) ≤ μ (alive n ∩ kept X D n) := by
  induction n with
  | zero => simp [kept,h.start]
  | succ n ih =>
    rw [Finset.prod_range_succ,mul_comm _ (p n),mul_assoc]
    rw [h.all_dates,← h.restricted] at ih
    rw [h.all_dates,held,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (mul_le_mul' le_rfl ih).trans (Renewal.one_step_lower _ (K n)
      (h.region _) (h.region _) (hp n))

end Checked
end RenewableSelfRevision.Counting
