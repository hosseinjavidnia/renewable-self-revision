import RenewableSelfRevision.HistoricalFieldAudit.Counts
import RenewableSelfRevision.PeriodAudit.Range
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {N : ℝ → ℕ} {a b e t : ℝ}

theorem clocks (hm : Monotone N)
    (ht : Tendsto (fun u => (N u:ℝ)/u) atTop (𝓝 1)) (hb : 0 < b) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ b → |(N (n*t) : ℝ)/n-t| ≤ e := by
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp ht _ (div_pos he hb)).and (eventually_gt_atTop (0:ℝ)))
  have hz : Tendsto (fun n : ℕ => (N A : ℝ)/n + A/n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(N A:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).add ((tendsto_const_nhds (x:=A)).div_atTop
        tendsto_natCast_atTop_atTop)
  filter_upwards [hz.eventually_le_const he,eventually_gt_atTop 0] with n hn hn'
  intro t ht' hu
  have hp : (0:ℝ) < n := by positivity
  rcases le_total A (n*t) with hg|hg
  · obtain ⟨hw,hh⟩ := hA _ hg
    rw [Real.dist_eq] at hw
    have hl := mul_le_mul_of_nonneg_right hw.le ht'
    have heq : ((N (n*t):ℝ)/(n*t)-1)*t = (N (n*t):ℝ)/n-t := by
      have h : 0 < t := pos_of_mul_pos_right hh hp.le
      field_simp
    rw [←heq,abs_mul,abs_of_nonneg ht']
    exact hl.trans ((mul_le_mul_of_nonneg_left hu (div_pos he hb).le).trans_eq
      (div_mul_cancel₀ _ hb.ne'))
  have h1 : (N (n*t) : ℝ)/n ≤ (N A : ℝ)/n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm hg)) hp.le
  have h2 : t ≤ A/n := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (N A:ℝ)/n by positivity,
    show 0 ≤ (N (n*t):ℝ)/n by positivity],by linarith⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι]
theorem uniform (N : ι → Ω → ℝ → ℕ)
    (hu : ∀ i, ∀ᵐ w ∂μ, Monotone (N i w))
    (hm : ∀ i, ∀ n : ℕ, Measurable (fun w => N i w ((n:ℝ)^2)))
    (h : ∀ i, ∀ n j : ℕ, μ.real {w | N i w ((n:ℝ)^2)=j} = Predictor.poisson ((n:ℝ)^2) j) :
    ∀ᵐ w ∂μ, ∀ b e : ℝ, 0 < b → 0 < e →
      ∀ᶠ n : ℕ in atTop, ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ b → |(N i w (n*t):ℝ)/n-t| ≤ e := by
  have hs := ae_all_iff.mpr (fun i => (hu i).and (HistoricalFieldAudit.counts _ (hu i) (hm i) (h i)))
  filter_upwards [hs] with w hw
  intro b e hb he
  exact eventually_all.mpr fun i => clocks (hw i).1 (hw i).2 hb he

end RenewableSelfRevision.FluidAudit
