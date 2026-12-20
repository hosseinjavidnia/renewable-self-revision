import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Topology Filter

noncomputable section

namespace RenewableSelfRevision.Learning

variable {f : ℝ → ℝ} {M h : ℝ}

theorem positive_remainder (h0 : 0 < h) (hf : ContDiff ℝ 3 f)
    (hd : ∀ x ∈ Ioo 0 h, |iteratedDeriv 3 f x| ≤ M) :
    |f h - (f 0 + h * deriv f 0 + h^2/2 * iteratedDeriv 2 f 0)| ≤ M * h^3/6 := by
  obtain ⟨x,hx,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) h0 hf.contDiffOn
  have hh (n : ℕ) (hn : n ≤ 3) : iteratedDerivWithin n f (Icc 0 h) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h0)
      (hf.contDiffAt.of_le (by exact_mod_cast hn)) ⟨le_rfl, h0.le⟩
  rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0,
    taylor_within_zero_eval, hh 1 (by decide), hh 2 (by decide), iteratedDeriv_one] at he
  norm_num [Nat.factorial, smul_eq_mul] at he
  rw [show f h - (f 0 + h * deriv f 0 + h^2/2 * iteratedDeriv 2 f 0) =
    iteratedDeriv 3 f x * h^3 / 6 by linarith]
  rw [abs_div, abs_mul, abs_pow, abs_of_pos h0, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  gcongr
  exact hd x hx

theorem central_bias (h0 : 0 < h) (hf : ContDiff ℝ 3 f)
    (hd : ∀ x ∈ Icc (-h) h, |iteratedDeriv 3 f x| ≤ M) :
    |(f h - f (-h))/(2*h) - deriv f 0| ≤ M*h^2/6 := by
  have hp := positive_remainder (M := M) h0 hf fun x hx =>
    hd x ⟨by linarith [hx.1], hx.2.le⟩
  have hm := positive_remainder (M := M) (f := fun x => f (-x)) h0
    (hf.comp (contDiff_id.neg)) (fun x hx => by
      rw [iteratedDeriv_comp_neg]
      simpa using hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [iteratedDeriv_comp_neg, deriv_comp_neg] at hm
  norm_num [smul_eq_mul] at hm
  rw [abs_le] at hp hm ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith

theorem paid_difference (h0 : 0 < h) (hf : ContDiff ℝ 3 f)
    (hd : ∀ x ∈ Icc (-h) h, |iteratedDeriv 3 f x| ≤ M)
    {xp xm sp sm bplus bminus V r : ℝ}
    (tp : |sp - f h| ≤ bplus) (tm : |sm - f (-h)| ≤ bminus)
    (ep : |xp - sp| ≤ 2*V*r) (em : |xm - sm| ≤ 2*V*r) :
    |(xp-xm)/(2*h) - deriv f 0| ≤
      2*V*r/h + (bplus+bminus)/(2*h) + M*h^2/6 := by
  have hh := central_bias h0 hf hd
  have ht : |(xp-xm)/(2*h) - (f h-f (-h))/(2*h)| ≤
      2*V*r/h + (bplus+bminus)/(2*h) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*h),
      div_le_iff₀ (by positivity), abs_le]
    rw [abs_le] at tp tm ep em
    rw [add_mul, mul_left_comm _ (2:ℝ), div_mul_cancel₀ _ h0.ne',
      div_mul_cancel₀ _ (by positivity)]
    constructor <;> linarith
  exact (abs_sub_le _ _ _).trans (add_le_add ht hh)

end RenewableSelfRevision.Learning
