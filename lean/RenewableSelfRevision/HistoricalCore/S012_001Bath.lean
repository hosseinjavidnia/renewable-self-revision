import RenewableSelfRevision.HistoricalCore.S012_001_004
import RenewableSelfRevision.Boundary.Wait

/-! S12.1. Stationary accounting and the separate mean extraction bound
for a single bath and common Hamiltonian at the two endpoints. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open MeasureTheory Real Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem stationary (q : X → Account)
    (hs : Integrable (fun x => (q x).start) μ)
    (hp : Integrable (fun x => (q x).pulses) μ)
    (he : Integrable (fun x => (q x).exchange) μ)
    (hr : Integrable (fun x => (q x).revision) μ)
    (ho : Integrable (fun x => (q x).other) μ)
    (hb : ∀ᵐ x ∂μ, (q x).balance)
    (same : ∫ x, (q x).remaining ∂μ = ∫ x, (q x).start ∂μ) :
    (∫ x, (q x).pulses ∂μ) + (∫ x, (q x).exchange ∂μ) =
      (∫ x, (q x).revision ∂μ) + (∫ x, (q x).other ∂μ) := by
  have ha : (fun x => (q x).remaining) =ᵐ[μ]
      (fun x => (q x).start + (q x).pulses + (q x).exchange - (q x).revision - (q x).other) := hb
  erw [integral_congr_ae ha,integral_sub (((hs.add hp).add he).sub hr) ho,
    integral_sub ((hs.add hp).add he) hr,integral_add (hs.add hp) he,integral_add hs hp] at same
  linarith

namespace Bath
variable {E g p q : X → ℝ} {τ z : ℝ}

structure Reference (μ : Measure X) (E g : X → ℝ) (τ z : ℝ) : Prop where
  warm : 0 < τ
  positive : ∀ᵐ x ∂μ, 0 < g x
  gibbs : ∀ᵐ x ∂μ, τ * log (g x) = -E x - z
  mass : ∫ x, g x ∂μ = 1
  finite : Integrable g μ

structure Density (μ : Measure X) (E p : X → ℝ) : Prop where
  positive : ∀ᵐ x ∂μ, 0 ≤ p x
  mass : ∫ x, p x ∂μ = 1
  finite : Integrable p μ
  finiteMean : Integrable (fun x => p x * E x) μ
  finiteEnt : Integrable (fun x => p x * log (p x)) μ

def divergence (μ : Measure X) (p g : X → ℝ) := ∫ x, p x * log (p x / g x) ∂μ
def energy (μ : Measure X) (E p : X → ℝ) := ∫ x, p x * E x ∂μ
def entropy (μ : Measure X) (p : X → ℝ) := -(∫ x, p x * log (p x) ∂μ)

theorem identity (r : Reference μ E g τ z) (d : Density μ E p) :
    0 ≤ τ * divergence μ p g ∧
    τ * divergence μ p g = energy μ E p - τ * entropy μ p + z := by
  let f := fun x => τ * (p x * log (p x / g x))
  have h : f =ᵐ[μ] (fun x => τ * (p x * log (p x)) + p x * E x + p x * z) := by
    filter_upwards [r.positive,r.gibbs,d.positive] with x hx he hp
    unfold f
    rcases hp.eq_or_lt with he'|hp
    · simp [←he']
    rw [log_div hp.ne' hx.ne']
    linarith [congrArg (fun y => p x * y) he]
  have hi := ((d.finiteEnt.const_mul τ).add d.finiteMean).add (d.finite.mul_const z)
  have he : τ * divergence μ p g = ∫ x, f x ∂μ := (integral_const_mul τ _).symm
  rw [he]
  constructor
  · have hg : (fun x => τ * (p x - g x)) ≤ᵐ[μ] f := by
      filter_upwards [r.positive,d.positive] with x hx hp
      apply mul_le_mul_of_nonneg_left _ r.warm.le
      rcases hp.eq_or_lt with h0|hp
      · simp [←h0,hx.le]
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hx hp)) hp.le
      rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,log_div hx.ne' hp.ne'] at hlog
      rw [log_div hp.ne' hx.ne']
      linarith
    have hu := integral_mono_ae ((d.finite.sub' r.finite).const_mul τ) (hi.congr h.symm) hg
    simpa [integral_const_mul,integral_sub d.finite r.finite,d.mass,r.mass] using hu
  erw [integral_congr_ae h,integral_add ((d.finiteEnt.const_mul τ).add d.finiteMean)
    (d.finite.mul_const z),integral_add (d.finiteEnt.const_mul τ) d.finiteMean,
    integral_const_mul,integral_mul_const,d.mass,energy,entropy]
  ring

/-- Mean net output work W. Heat Q enters from the one bath.
Entropy is dimensionless and τ is Boltzmann's constant times temperature. -/
theorem extract (r : Reference μ E g τ z) (d : Density μ E p) (e : Density μ E q)
    {Q W : ℝ}
    (balance : energy μ E q - energy μ E p = Q - W)
    (production : Q ≤ τ * (entropy μ q - entropy μ p)) :
    W ≤ τ * divergence μ p g - τ * divergence μ q g ∧ W ≤ τ * divergence μ p g := by
  obtain ⟨_,hp⟩ := identity r d
  obtain ⟨hn,hq⟩ := identity r e
  constructor <;> linarith

end Bath
end RenewableSelfRevision.HistoricalCore
