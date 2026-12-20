import RenewableSelfRevision.FluidAudit.Cut
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {τ : Ω → ℝ≥0∞} {X : ℕ → Ω → ℕ} {σ : ℕ → Ω → ℝ}
  {a b r : ℝ} {K n₀ : ℕ}

namespace Cap
variable (h : Cap μ τ X σ n₀ a b) (hb : 0 < b) (hr : 0 < r) (hu : r ≤ 1)
    (hs : a*r ≤ b/2) (hk : a ≤ b*K)
include h hb hr hu hs hk

theorem limit :
    ∀ᵐ u ∂μ, τ u ≤ ⨆ n, ENNReal.ofReal (σ n u) := by
  let A (k : ℕ) := {u | ∀ n ≥ k, n ≤ X n u}
  have hz (k : ℕ) : μ (A k) = 0 := by
    have hu' := tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos hr K)
    have ht := (tendsto_const_nhds (x:=potential r K n₀)).div_atTop hu'
    have hh : μ.real (A k) ≤ 0 := by
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with n hn hn'
      exact le_trans (measureReal_mono (fun _ hw => hw n hn)) (h.small hb hr hu hs hk n hn')
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hh measureReal_nonneg)
  have he : ∀ᵐ u ∂μ, u ∉ ⋃ k, A k := by
    rw [ae_iff]
    convert measure_iUnion_null hz using 2
    ext x; simp
  filter_upwards [he] with u hu'
  by_contra! hlt
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (hlt.trans_le le_top).ne
  refine hu' (mem_iUnion.mpr ⟨k,fun n hn => ?_⟩)
  have hi := le_iSup (fun j => ENNReal.ofReal (σ j u)) n
  have he' := hi.trans_lt (hk.trans_le (Nat.cast_le.mpr hn))
  apply h.cutoff n u (hi.trans_lt hlt)
  simpa [ENNReal.toReal_ofReal (h.positive n u)] using
    (ENNReal.toReal_lt_toReal he'.ne_top (ENNReal.natCast_ne_top n)).mpr he'

theorem duration :
    (∫⁻ u, τ u ∂μ) ≤ ENNReal.ofReal (potential r K n₀ / (b/2*r^K)) := by
  apply (lintegral_mono_ae (h.limit hb hr hu hs hk)).trans
  rw [lintegral_iSup' (f:=fun n u => ENNReal.ofReal (σ n u))
    (fun n => (h.clock n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun u _ _ hle => ENNReal.ofReal_le_ofReal (h.monotone hle u))]
  apply iSup_le
  intro n
  rw [←ofReal_integral_eq_lintegral_ofReal (h.clock n) (Eventually.of_forall (h.positive n))]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity : 0 < b/2*r^K)]
  have he : 0 ≤ ∫ u, potential r K (X n u) ∂μ :=
    integral_nonneg (fun _ => le_trans (by positivity) (lower hr hu _ _))
  linarith [h.control hb hr hu hs hk n]

omit hr hu hs hk in
theorem finite (ha : 0 ≤ a) : (∫⁻ u, τ u ∂μ) < ⊤ ∧ ∀ᵐ u ∂μ, τ u ≠ ⊤ := by
  obtain ⟨r,K,h1,h2,h3,h4⟩ := parameters ha hb
  have hm := (h.duration hb h1 h2 h3 h4).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hm,(ae_lt_top h.seen hm.ne).mono fun _ hz => hz.ne⟩

end Cap

end RenewableSelfRevision.FluidAudit
