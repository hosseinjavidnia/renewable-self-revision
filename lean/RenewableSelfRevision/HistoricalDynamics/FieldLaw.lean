import RenewableSelfRevision.HistoricalDynamics.Fields
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.PSeries

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Fields
open Filter Topology MeasureTheory Real

theorem interpolate {A : ℝ → ℝ} (hA : Monotone A) {L : ℝ} {d : ℕ}
    (hl : Tendsto (fun n : ℕ => A ((n:ℝ)^d) / (n:ℝ)^d) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => A (x^d) / x^d) atTop (𝓝 L) := by
  have ht (i : ℝ → ℕ) (hi : Tendsto i atTop atTop)
      (h : Tendsto (fun x => (i x:ℝ)/x) atTop (𝓝 1)) :
      Tendsto (fun x : ℝ => A ((i x:ℝ)^d) / x^d) atTop (𝓝 L) := by
    have hh := (hl.comp hi).mul (h.pow d)
    rw [one_pow,mul_one] at hh
    apply hh.congr'
    filter_upwards [hi.eventually (eventually_gt_atTop 0)] with x hx
    dsimp
    rw [div_pow]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht Nat.floor tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (ht Nat.ceil tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right
      (hA (pow_le_pow_left₀ (by positivity) (Nat.floor_le hx.le) d)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right
      (hA (pow_le_pow_left₀ hx.le (Nat.le_ceil _) d)) (by positivity)

theorem squares {A : ℝ → ℝ} (hA : Monotone A) {L : ℝ}
    (hl : Tendsto (fun n : ℕ => A ((n:ℝ)^2) / (n:ℝ)^2) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => A t / t) atTop (𝓝 L) := by
  have ht : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop (x^2)] with y hy
    exact (le_abs_self x).trans (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hy)
  apply ((interpolate hA hl).comp ht).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [Real.sq_sqrt hx]

theorem clock {a : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hu : Tendsto (fun t => a t/t) atTop (𝓝 g)) {r : ℝ} (hr : 0 < r)
    (τ : ℝ) {N : ℝ → ℝ} (hN : Monotone N)
    (hl : Tendsto (fun n : ℕ => N n/n) atTop (𝓝 1))
    (E : ℝ → ℝ) (he : ∀ t ≥ τ, |E t - N (r*(a t-a τ))/3| ≤ 2) :
    Tendsto (fun t => E t/t) atTop (𝓝 (r*g/3)) := by
  have hc : Tendsto (fun t => r*(a t-a τ)/t) atTop (𝓝 (r*g)) := by
    have h := (hu.sub (tendsto_const_nhds (x := a τ) |>.div_atTop tendsto_id)).const_mul r
    simp only [sub_zero] at h
    exact h.congr (fun t => by dsimp; ring)
  have ht : Tendsto (fun t => r*(a t-a τ)) atTop atTop := by
    apply ((hc.pos_mul_atTop (mul_pos hr hg)) tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [hx.ne']
  have hi : Tendsto (fun x => N x/x) atTop (𝓝 1) :=
    by simpa using interpolate hN (d := 1) (by simpa using hl)
  have hd : Tendsto (fun t => N (r*(a t-a τ))/3/t) atTop (𝓝 (r*g/3)) := by
    have h := ((hi.comp ht).mul hc).div_const 3
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    dsimp
    rw [← mul_div_assoc,div_mul_cancel₀ _ hx.ne',div_right_comm]
  have hh : Tendsto (fun t => (E t - N (r*(a t-a τ))/3)/t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop τ] with x hx hx'
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (he x hx') hx.le
  simpa only [zero_add,sub_div,sub_add_cancel] using hh.add hd

end RenewableSelfRevision.HistoricalDynamics.Fields
