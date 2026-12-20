import RenewableSelfRevision.Reversal.Taylor
import RenewableSelfRevision.Reversal.Coboundary

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Perron Perron.Block Asymptotics Sensitivity
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

def feed (P : ℝ → Block S A) (W : ℝ → S → A → ℝ) (o : S) (a : ℝ) :=
  (P a).localMean (W a) o

def noise (P : ℝ → Block S A) (W : ℝ → S → A → ℝ) (o : S) (a : ℝ) :=
  covariance (W a) (W a) o (P a).eigen.law

structure Forcing (P : ℝ → Block S A) (J : S → A → ℝ)
    (θ : ℝ) (W : ℝ → S → A → ℝ) : Prop extends Series P J where
  positive : 0 < θ
  gauge : ∀ᶠ a in 𝓝 0, ∃ φ : S → ℝ, ∀ i x, 0 < (P a).p i x →
    W a i x = θ*a*J i x + φ i - φ ((P a).dest i x)

namespace Forcing
variable {P : ℝ → Block S A} {J : S → A → ℝ} {θ : ℝ} {W : ℝ → S → A → ℝ}
  (o : S) (h : Forcing P J θ W)
include h

theorem scales : ∀ᶠ a in 𝓝 0,
    feed P W o a = θ*a*current P J o a ∧
    noise P W o a = (θ*a)^2 * variance P J o a := by
  filter_upwards [h.gauge] with a ha
  obtain ⟨φ,hφ⟩ := ha
  simpa only [add_zero] using measured (M := P a) (J := J) (W := W a) o (θ*a) 0 φ
    (by simpa only [add_zero] using hφ)

theorem cubic :
    (fun a => feed P W o a - θ*(a^2*variance P J o 0/2)) =O[𝓝 0] (fun a => a^3) ∧
    (fun a => noise P W o a - θ^2*a^2*variance P J o 0) =O[𝓝 0] (fun a => a^3) := by
  obtain ⟨hm,hv⟩ := h.expansion o θ
  exact ⟨hm.congr' ((h.scales o).mono fun _ hh => by dsimp only; rw [hh.1]) EventuallyEq.rfl,
    hv.congr' ((h.scales o).mono fun _ hh => by dsimp only; rw [hh.2]) EventuallyEq.rfl⟩

theorem active (hv : 0 < variance P J o 0) : ∀ᶠ a in 𝓝[≠] 0,
    0 < feed P W o a ∧ 0 < noise P W o a := by
  have hw : Tendsto (variance P J o) (𝓝[≠] 0) (𝓝 (variance P J o 0)) :=
    (h.regular o).2.continuousAt.continuousWithinAt
  have hh := h.positive
  filter_upwards [self_mem_nhdsWithin, (h.slope o).eventually_const_lt (half_pos hv),
      hw.eventually_const_lt hv,(h.scales o).filter_mono nhdsWithin_le_nhds] with a ha hm hv he
  have hn : a ≠ 0 := ha
  rw [he.1,he.2,show θ*a*current P J o a = θ*a^2*(current P J o a/a) by field_simp]
  exact ⟨by positivity,by positivity⟩

theorem ratio (hv : 0 < variance P J o 0) :
    Tendsto (fun a => (π^2*noise P W o a/8)/(θ*feed P W o a)) (𝓝[≠] 0) (𝓝 (π^2/4)) := by
  have hw : Tendsto (variance P J o) (𝓝[≠] 0) (𝓝 (variance P J o 0)) :=
    (h.regular o).2.continuousAt.continuousWithinAt
  have hh := h.positive
  have he := ((hw.const_mul (π^2)).div_const 8).div (h.slope o) (half_pos hv).ne'
  rw [show (π^2*variance P J o 0/8)/(variance P J o 0/2) = π^2/4 by field_simp; norm_num] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(h.scales o).filter_mono nhdsWithin_le_nhds,
    (h.slope o).eventually_const_lt (half_pos hv)] with a ha hn hp
  have hu : a ≠ 0 := ha
  have hv : current P J o a ≠ 0 := left_ne_zero_of_mul (show current P J o a * a⁻¹ ≠ 0 from hp.ne')
  simp only [Pi.div_apply,hn.1,hn.2]
  field_simp

end Forcing
end RenewableSelfRevision.Reversal
