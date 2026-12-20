import RenewableSelfRevision.FluidAudit.Potential
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {τ : Ω → ℝ≥0∞} {X : ℕ → Ω → ℕ} {σ : ℕ → Ω → ℝ}
  {a b r : ℝ} {K n₀ : ℕ}

/-- The process is stopped by time n or on hitting 0 or the increasing count cap.
This interface only needs the rate identity at each bounded restriction. -/
structure Cap (μ : Measure Ω) (τ : Ω → ℝ≥0∞) (X : ℕ → Ω → ℕ)
    (σ : ℕ → Ω → ℝ) (n₀ : ℕ) (a b : ℝ) : Prop where
  seen : Measurable τ
  obs : ∀ n, Measurable (X n)
  clock : ∀ n, Integrable (σ n) μ
  positive : ∀ n u, 0 ≤ σ n u
  monotone : Monotone σ
  cutoff : ∀ n u, ENNReal.ofReal (σ n u) < τ u → (σ n u < n) → n ≤ X n u
  generator : ∀ n (v : ℕ → ℝ), Integrable (fun u => v (X n u)) μ ∧
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∫ u, v (X n u) ∂μ) = v n₀ + ∫ u, G u ∂μ ∧
      ∀ᵐ u ∂μ, ∃ d : ℝ → ℝ,
        IntervalIntegrable d volume 0 (σ n u) ∧ (∫ t in (0:ℝ)..σ n u, d t) = G u ∧
        ∀ t ∈ Ioo (0:ℝ) (σ n u), ∃ (i : ℕ) (p l : ℝ), p ≤ a*(i+1) ∧ b*(i+1)^2 ≤ l ∧
          d t = p*(v (i+2)-v (i+1)) + l*(v i-v (i+1))

namespace Cap
variable (h : Cap μ τ X σ n₀ a b) (hb : 0 < b) (hr : 0 < r) (hu : r ≤ 1)
    (hs : a*r ≤ b/2) (hk : a ≤ b*K)
include h hb hr hu hs hk

omit [IsProbabilityMeasure μ] in
theorem control (n : ℕ) :
    (∫ u, potential r K (X n u) ∂μ) + (b/2*r^K)*(∫ u, σ n u ∂μ) ≤ potential r K n₀ := by
  obtain ⟨_,G,hG,hg,hc⟩ := h.generator n (potential r K)
  have he : G ≤ᵐ[μ] fun u => -(b/2*r^K)*σ n u := by
    filter_upwards [hc] with u hu'
    obtain ⟨d,hint,hval,hd⟩ := hu'
    have hw : (∫ t in (0:ℝ)..σ n u, d t) ≤ ∫ _ in (0:ℝ)..σ n u, -(b/2*r^K) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (h.positive _ _) hint intervalIntegrable_const
      intro t ht
      obtain ⟨i,p,l,hi,hl,hf⟩ := hd t ht
      rw [hf]
      exact decrease hb hr hu hs hk hi hl
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm _ (-(b/2*r^K)),hval] at hw
  have hx := integral_mono_ae hG ((h.clock n).const_mul _) he
  rw [integral_const_mul] at hx
  linarith

theorem small (n : ℕ) (hn : 0 < n) :
    μ.real {u | n ≤ X n u} ≤ potential r K n₀ / (n*r^K) := by
  let A := {u | n ≤ X n u}
  have hm : MeasurableSet A := measurableSet_le measurable_const (h.obs n)
  have hl : A.indicator (fun _ => (n:ℝ)*r^K) ≤ fun u => potential r K (X n u) := by
    intro u
    apply le_trans _ (lower hr hu K (X n u))
    by_cases he : u ∈ A
    · rw [indicator_of_mem he]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (pow_nonneg hr.le _)
    rw [indicator_of_notMem he]
    positivity
  have hh := integral_mono ((integrable_const _).indicator hm) (h.generator n (potential r K)).1 hl
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at hh
  have hy : 0 ≤ (∫ u, σ n u ∂μ) := integral_nonneg (h.positive n)
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)*r^K)).mpr
    (hh.trans ((le_add_of_nonneg_right (by positivity)).trans (h.control hb hr hu hs hk n)))
end Cap

end RenewableSelfRevision.FluidAudit
