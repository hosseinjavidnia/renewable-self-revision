import RenewableSelfRevision.Response.Score
import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {z δ w α : ℝ}

namespace Assay
variable (T : Assay μ F)

/-- A centred trial of range two for the normalised score.
The centring equality uses the law of this very completion indicator. -/
def Drift (δ w : ℝ) :=
  ∃ U : Trials μ F, U.keep = T.keep ∧
    ∀ n, ∀ᵐ ω ∂μ, T.keep n ω = 1 →
      δ+w/2*(U.mark n ω-U.mean n ω) ≤ T.mark n ω-T.beta n ω

theorem predictable_drift (h : ∀ n, ∀ᵐ ω ∂μ, T.keep n ω = 1 →
    δ ≤ T.mean n ω - T.beta n ω) : T.Drift δ 2 := by
  refine ⟨T.toTrials,rfl,fun n => ?_⟩
  filter_upwards [h n] with ω hh
  intro hk
  linarith [hh hk]

theorem normalized {b x y : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ 1) (hy : y ∈ Icc 0 b) :
    |(2*(x-y)+b)/(2+b)| ≤ 1 := by
  have hh := abs_le.mp hx
  rw [abs_div,abs_of_pos (show 0 < 2+b by positivity),div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith [hh.1,hy.2],by linarith [hh.2,hy.1]⟩

theorem bounded_drift (U : Trials μ F) (hk : U.keep = T.keep)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, ∀ᵐ ω ∂μ, T.keep n ω = 1 →
      U.mark n ω = (2*(T.mark n ω-T.beta n ω)+b)/(2+b) ∧
      (2*δ+b)/(2+b) ≤ U.mean n ω) : T.Drift δ (2+b) := by
  refine ⟨U,hk,fun n => ?_⟩
  filter_upwards [h n] with ω hh
  intro hω
  obtain ⟨he,hf⟩ := hh hω
  have hpos : 0 < 2+b := by positivity
  rw [eq_div_iff hpos.ne'] at he
  rw [div_le_iff₀ hpos] at hf
  linarith

theorem fixed_threshold (hδ : 0 < δ) (hα : 0 < α) {n s : ℝ}
    (hn : 8*log (1/α)/δ^2 ≤ n) (hs : n*δ/2 ≤ s) :
    1/α ≤ evidence s n (δ/2) := by
  rw [div_le_iff₀ (sq_pos_of_pos hδ)] at hn
  rw [evidence,← log_le_iff_le_exp (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs hδ.le]

variable [IsProbabilityMeasure μ]

def miss (n : ℝ) (P : ℕ → Ω → Prop) :=
  {ω | ∃ k, T.count k ω = n ∧ ¬ P k ω}

theorem detection (hδ : 0 < δ) (hw : 0 < w) (h : T.Drift δ w)
    (n : ℝ) (P : ℕ → Ω → Prop)
    (hp : ∀ k ω, T.count k ω = n → n*δ/2 ≤ T.total k ω → P k ω) :
    μ.real (T.miss n P) ≤ exp (-(n*δ^2/(2*w^2))) := by
  obtain ⟨U,hk,hu⟩ := h
  let a := exp (n*δ^2/(2*w^2))
  have hs : T.miss n P ≤ᵐ[μ] {ω | ∃ k, a ≤ capital U (-(δ/w)) k ω} := by
    filter_upwards [ae_all_iff.mpr hu] with ω hω
    rintro ⟨k,he,hc⟩
    have hh : T.total k ω < n*δ/2 := lt_of_not_ge (fun hh => hc (hp k ω he hh))
    have ht : retained U k ω = n := by simpa [retained,count,hk] using he
    have hv : retained U k ω * δ + w/2*centeredScore U k ω ≤ T.total k ω := by
      unfold retained centeredScore total increment
      rw [sum_mul,mul_sum,←sum_add_distrib,hk]
      apply sum_le_sum
      intro i _
      rcases T.keep_cases i ω with hx|hx
      · simp [hx]
      simpa only [hx,one_mul] using hω i hx
    rw [ht] at hv
    have hy : centeredScore U k ω ≤ -(n*δ/w) := by
      rw [←neg_le_neg_iff,neg_neg,div_le_iff₀ hw]
      linarith
    refine ⟨k,?_⟩
    rw [capital,ht]
    apply exp_le_exp.mpr
    apply le_trans (b := -(δ/w) * -(n*δ/w)-n*(-(δ/w))^2/2)
    · apply le_of_eq
      field_simp
      ring
    exact (by
      linarith [mul_le_mul_of_nonpos_left hy (show -(δ/w) ≤ 0 by exact neg_nonpos.mpr (by positivity))])
  rw [exp_neg,← one_div]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)).trans (trial_crossing U _ (exp_pos _))

theorem fixed_power (hδ : 0 < δ) (hw : 0 < w) (h : T.Drift δ w)
    (hα : 0 < α) {n : ℝ} (hn : 8*log (1/α)/δ^2 ≤ n) :
    μ.real (T.miss n (fun k ω => 1/α ≤ T.wealth (δ/2) k ω)) ≤
      exp (-(n*δ^2/(2*w^2))) := by
  refine T.detection hδ hw h n _ (fun k ω he hs => ?_)
  rw [wealth,he]
  exact fixed_threshold hδ hα hn hs

end Assay
end RenewableSelfRevision.Response

