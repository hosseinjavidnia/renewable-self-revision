import RenewableSelfRevision.HistoricalFormation.Period
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Filter Real Topology Finset

variable {a b d u v : ℕ → ℝ} {M c r t : ℝ}

theorem vanish (h : Tendsto d atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, |u n| ≤ M) :
    Tendsto (fun n => d n*u n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (show Tendsto (fun n => |d n| * M) atTop (𝓝 0) by simpa using h.abs.mul_const M)
  filter_upwards [hu] with n hn
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem divide (h : Tendsto d atTop (𝓝 0)) (hc : 0 < c)
    (hu : ∀ᶠ n in atTop, c ≤ u n) : Tendsto (fun n => d n / u n) atTop (𝓝 0) := by
  simp only [div_eq_mul_inv]
  refine vanish (M:=c⁻¹) h ?_
  filter_upwards [hu] with n hn
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le hn))]
  simpa using one_div_le_one_div_of_le hc hn

theorem ratio (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (ha : ∀ n, |a n| ≤ M) (hc : 0 < c) (hu : ∀ n, c ≤ u n) :
    Tendsto (fun n => (a n+b n)/(u n+d n) - a n/u n) atTop (𝓝 0) := by
  have hh : ∀ᶠ n in atTop, c/2 ≤ u n + d n := by
    filter_upwards [hd.eventually_const_lt (show -c/2 < 0 by linarith)] with n hn
    linarith [hu n]
  have hw := (divide hb (half_pos hc) hh).sub (divide (divide
    (vanish hd (Eventually.of_forall ha)) hc (Eventually.of_forall hu)) (half_pos hc) hh)
  rw [sub_zero] at hw
  refine hw.congr' ?_
  filter_upwards [hh] with n hn
  have hp := hc.trans_le (hu n)
  have he := (half_pos hc).trans_le hn
  field_simp
  ring

theorem leadSum (hr : 1 < r) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, r^j)/r^n) atTop (𝓝 (1/(r-1))) := by
  have hp : 0 < r := by linarith
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_atTop_of_one_lt hr).inv_tendsto_atTop).div_const (r-1)
  rw [sub_zero] at he
  refine he.congr (fun n => ?_)
  rw [geom_sum_eq hr.ne', Pi.inv_apply]
  field_simp

theorem smallPower (hr : 1 < r) (ht : 0 ≤ t) (h : t < r) :
    Tendsto (fun n : ℕ => t^n/r^n) atTop (𝓝 0) := by
  have hp : 0 < r := by linarith
  simp_rw [← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht hp.le) ((div_lt_one hp).mpr h)

theorem smallSum (hr : 1 < r) (ht : 0 ≤ t) (h : t < r) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, t^j)/r^n) atTop (𝓝 0) := by
  by_cases he : t=1
  · subst t
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hp : 0 < r := by linarith
  have hf := ((smallPower hr ht h).sub
    (tendsto_pow_atTop_atTop_of_one_lt hr).inv_tendsto_atTop).div_const (t-1)
  rw [sub_zero,zero_div] at hf
  refine hf.congr (fun n => ?_)
  rw [geom_sum_eq he, Pi.inv_apply]
  field_simp


end RenewableSelfRevision.HistoricalFormation.Floquet
