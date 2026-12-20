import RenewableSelfRevision.HistoricalDynamics.Selection
import Mathlib.MeasureTheory.Measure.GiryMonad
import RenewableSelfRevision.Renewal.Seat

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open MeasureTheory Real Filter Topology Renewal
open scoped ENNReal

/-- Two pre-failure stopping kernels, truncated by deadlines if desired. -/
theorem nested {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {K : X → Measure Y} {r : Y → ℝ≥0∞}
    (hk : AEMeasurable K ν) (hr : Measurable r) :
    (∫⁻ y, r y ∂(ν.bind K)) = ∫⁻ x, ∫⁻ y, r y ∂(K x) ∂ν :=
  Measure.lintegral_bind hk hr.aemeasurable

theorem sublaw {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ≥0∞} {a b : ℝ≥0∞} (h : ∀ᵐ x ∂ν, b ≤ f x) (hν : a ≤ ν Set.univ) :
    a * b ≤ ∫⁻ x, f x ∂ν := by
  refine le_trans ?_ (lintegral_mono_ae h)
  rw [lintegral_const,mul_comm]
  exact mul_le_mul_of_nonneg_left hν (zero_le b)

theorem joined {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {K : X → Measure Y} {r : Y → ℝ≥0∞}
    (hk : AEMeasurable K ν) (hr : Measurable r) {a b c : ℝ≥0∞}
    (hν : a ≤ ν Set.univ)
    (h : ∀ᵐ x ∂ν, b ≤ K x Set.univ ∧ ∀ᵐ y ∂K x, c ≤ r y) :
    a*b*c ≤ ∫⁻ y, r y ∂(ν.bind K) := by
  rw [nested hk hr,mul_assoc]
  exact sublaw (h.mono (fun _ hx => sublaw hx.2 hx.1)) hν

theorem opposed {a b t d : ℝ} (ha : 0 < a) (hd : b ≤ d) (ht : 0 ≤ t) :
    pulse a d t ≤ pulse a b t := by
  unfold pulse
  apply intervalIntegral.integral_mono_on ht
  · exact (by fun_prop : Continuous (fun u => a * exp (-(a+d)*u))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u => a * exp (-(a+b)*u))).intervalIntegrable _ _
  intro u hu
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) hu.1)) ha.le

theorem competitorBound {a b t l L : ℝ} (hl : 0 < l) (ha : l ≤ a)
    (hb : 0 ≤ b) (hd : b ≤ L) (ht : 0 < t) :
    l/(l+L) * (1-exp (-(l+L)*t)) ≤ pulse a b t := by
  rw [← pulse_eq _ hl (hb.trans hd)]
  apply le_trans (opposed hl hd ht.le)
  rcases ha.eq_or_lt with he|he
  · rw [he]
  exact (pulse_strict hl he hb ht).le

theorem allRateBound {a b t l L : ℝ} (hl : 0 < l) (ha : l ≤ a)
    (hb : 0 ≤ b) (h : a+b ≤ L) (ht : 0 < t) :
    l/L * (1-exp (-L*t)) ≤ pulse a b t := by
  simpa only [add_sub_cancel] using
    (competitorBound (L := L-l) hl ha hb (by linarith) ht)

theorem conditionalWindows {p : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (h0 : p 0 = 1) (hp : ∀ n, 0 ≤ p n) (h : ∀ i, p (i+1) ≤ p i * (1-c)) :
    (∀ n, p n ≤ (1-c)^n) ∧ Tendsto p atTop (𝓝 0) ∧
    Summable p ∧ ∑' n, p n ≤ 1/c := by
  have hn := sub_nonneg.mpr hu
  have hl : 1-c < 1 := by linarith
  have hh (n : ℕ) : p n ≤ (1-c)^n := by simpa [h0] using iterated hn h n
  have hg := hasSum_geometric_of_lt_one hn hl
  have hs := Summable.of_nonneg_of_le hp hh hg.summable
  refine ⟨hh,squeeze_zero hp hh (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl),hs,?_⟩
  simpa only [hg.tsum_eq,sub_sub_cancel,one_div] using hs.tsum_le_tsum hh hg.summable

theorem assemblyLower {b d u B D : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ht : B+D = 1) (hB : b*u ≤ B) (hD : D ≤ d*u) (hu : 1 ≤ u) :
    max b (b/(b+d)) ≤ B := by
  apply max_le
  · exact le_trans (by nlinarith : b ≤ b*u) hB
  apply (div_le_iff₀ (by positivity : 0 < b+d)).2
  nlinarith [mul_le_mul_of_nonneg_left hD hb.le, mul_le_mul_of_nonneg_left hB hd]

end RenewableSelfRevision.HistoricalDynamics
