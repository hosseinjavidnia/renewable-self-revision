import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Second-order expansions used in the characteristic function argument. -/
noncomputable section
namespace RenewableSelfRevision.Markov
open Filter Topology Finset

def Quadratic (f : ℝ → ℂ) (x y z : ℂ) : Prop :=
  Tendsto (fun t : ℝ => (f t - x - t*y)/(t:ℂ)^2) (𝓝[>] 0) (𝓝 z)

theorem Quadratic.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {x y z : ι → ℂ} (h : ∀ i ∈ s, Quadratic (f i) (x i) (y i) (z i)) :
    Quadratic (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  unfold Quadratic at *
  simp_rw [mul_sum,← sum_sub_distrib,sum_div]
  exact tendsto_finset_sum s h

theorem Quadratic.const_mul {f : ℝ → ℂ} {x y z : ℂ} (h : Quadratic f x y z) (a : ℂ) :
    Quadratic (fun t => a*f t) (a*x) (a*y) (a*z) := by
  unfold Quadratic at *
  refine (h.const_mul a).congr fun t => ?_
  ring

theorem Quadratic.mul_shift {f : ℝ → ℂ} {x y z : ℂ} (h : Quadratic f x y z)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (a : ℂ) :
    Quadratic (fun t => f t * (1+(t:ℂ)^2*a)) x y (z+x*a) := by
  unfold Quadratic at *
  refine (h.add (hf.mul_const a)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  field_simp
  ring

theorem small_t : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

theorem exp_linear (a : ℂ) :
    Quadratic (fun t : ℝ => Complex.exp (t*a)) 1 a (a^2/2) := by
  unfold Quadratic
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun t : ℝ => ‖(t:ℂ)‖ * ‖a‖^3 * Real.exp ‖t*a‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (small_t.norm.mul_const (‖a‖^3)).mul (small_t.mul_const a).norm.rexp
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have he : 0 < ‖(t:ℂ)‖ := norm_pos_iff.mpr hn
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (t*a) 3
  norm_num [sum_range_succ,Nat.factorial] at hh
  rw [show (Complex.exp (t*a) - 1 - t*a)/(t:ℂ)^2 - a^2/2 =
      (Complex.exp (t*a) - (1+t*a+(t*a)^2/2))/(t:ℂ)^2 by field_simp; ring,
    norm_div, norm_pow, div_le_iff₀ (by positivity)]
  convert hh using 1; norm_num [norm_mul,abs_of_pos (show 0 < t from ht)]; ring

theorem exp_quadratic (a : ℂ) :
    Quadratic (fun t : ℝ => Complex.exp ((t:ℂ)^2*a)) 1 0 a := by
  unfold Quadratic
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun t : ℝ => ‖(t:ℂ)‖^2 * ‖a‖^2 * Real.exp ‖(t:ℂ)^2*a‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((small_t.norm.pow 2).mul_const (‖a‖^2)).mul
      ((small_t.pow 2).mul_const a).norm.rexp
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have he : 0 < ‖(t:ℂ)‖ := norm_pos_iff.mpr hn
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp ((t:ℂ)^2*a) 2
  norm_num [sum_range_succ,Nat.factorial] at hh
  rw [mul_zero, sub_zero, show (Complex.exp ((t:ℂ)^2*a) - 1)/(t:ℂ)^2 - a =
      (Complex.exp ((t:ℂ)^2*a) - (1+(t:ℂ)^2*a))/(t:ℂ)^2 by field_simp; ring,
    norm_div, norm_pow, div_le_iff₀ (by positivity)]
  convert hh using 1; norm_num [norm_mul,norm_pow]; ring

end RenewableSelfRevision.Markov
