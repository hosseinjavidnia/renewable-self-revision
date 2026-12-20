import RenewableSelfRevision.HistoricalFieldClosure.Motion
import RenewableSelfRevision.Wiener.Transforms

/-! Deterministic convergence of left sums against arbitrary continuous paths. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset

def parts (f g w : ℝ → ℝ) (s t : ℝ) :=
  f t * w t - f s * w s - ∫ x in s..t, g x * w x

def left (f w : ℝ → ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range n, f (r k) * (w (r (k+1)) - w (r k))

theorem piece {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w) {s t : ℝ} (hst : s ≤ t)
    {ε : ℝ} (he : ∀ x ∈ Icc s t, |w x - w t| ≤ ε) :
    |f s * (w t - w s) - parts f g w s t| ≤ (∫ x in s..t, |g x|) * ε := by
  have e : f s * (w t - w s) - parts f g w s t =
      ∫ x in s..t, g x * (w x - w t) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub ((hg.mul hw).intervalIntegrable _ _)
        ((hg.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) (hg.intervalIntegrable s t)]
    unfold parts
    ring
  rw [e,← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_on hst
      ((hg.mul (hw.sub continuous_const)).abs.intervalIntegrable _ _)
      ((hg.abs.mul continuous_const).intervalIntegrable _ _) ?_)
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)

theorem bound_left {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w) {r : ℕ → ℝ} (hr : Monotone r)
    {n : ℕ} {ε : ℝ} (he : ∀ k < n, ∀ x ∈ Icc (r k) (r (k+1)), |w x - w (r (k+1))| ≤ ε) :
    |left f w r n - parts f g w (r 0) (r n)| ≤ (∫ x in r 0..r n, |g x|) * ε := by
  have e : parts f g w (r 0) (r n) =
      ∑ k ∈ range n, parts f g w (r k) (r (k+1)) := by
    unfold parts
    rw [sum_sub_distrib,sum_range_sub (fun k => f (r k) * w (r k)),
      intervalIntegral.sum_integral_adjacent_intervals
        (a:=r) (fun _ _ => (hg.mul hw).intervalIntegrable _ _)]
  rw [e,left,← sum_sub_distrib,
    ← intervalIntegral.sum_integral_adjacent_intervals
      (a:=r) (fun _ _ => hg.abs.intervalIntegrable _ _),sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    fun k hk => piece hd hg hw (hr (Nat.le_succ k)) (he k (mem_range.mp hk)))

theorem limit_left {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w)
    (r : ℕ → ℕ → ℝ) (hr : ∀ n, Monotone (r n))
    {s t : ℝ} (h0 : ∀ n, r n 0 = s) (h1 : ∀ n ≥ 1, r n n = t)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < n, r n (k+1) - r n k < δ) :
    Tendsto (fun n => left f w (r n) n) atTop (𝓝 (parts f g w s t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := ∫ x in s..t, |g x|
  have hb : 0 ≤ B := intervalIntegral.integral_nonneg
    (by simpa only [h0,h1 1 le_rfl] using hr 1 (Nat.zero_le 1)) (fun _ _ => abs_nonneg _)
  let e := ε / (B+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s:=Icc s t) hw.continuousOn) e he
  filter_upwards [eventually_ge_atTop 1,hmesh δ hδ] with n hn hm
  have hp (k) (hk : k < n) (x : ℝ) (hx : x ∈ Icc (r n k) (r n (k+1))) :
      |w x - w (r n (k+1))| ≤ e := by
    have hl := hr n (Nat.zero_le k)
    have hh := hr n (Nat.succ_le_of_lt hk)
    rw [h0] at hl
    rw [h1 n hn] at hh
    have h := hu x ⟨hl.trans hx.1,hx.2.trans hh⟩ (r n (k+1))
      ⟨(hl.trans hx.1).trans hx.2,hh⟩ (by
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact (sub_le_sub_left hx.1 _).trans_lt (hm k hk))
    rw [Real.dist_eq] at h
    exact h.le
  have h := bound_left hd hg hw (hr n) hp
  rw [h0,h1 n hn] at h
  rw [Real.dist_eq]
  refine h.trans_lt (show B * e < ε from ?_)
  have : (B+1)*e = ε := by unfold e; field_simp
  linarith

end RenewableSelfRevision.Modes

