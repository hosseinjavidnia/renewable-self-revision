import RenewableSelfRevision.Predictor.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical

variable {u : ℝ} {m n : ℕ}

def corner (u : ℝ) (m : ℕ) := (1+u/m)^m

theorem corner_le (hm : 0 < (m : ℝ)) (hu : 0 ≤ 1+u/m) :
    corner u m ≤ exp u := by
  refine (pow_le_pow_left₀ hu (show 1+u/m ≤ exp (u/m) by rw [add_comm];exact add_one_le_exp _) m).trans_eq ?_
  rw [←exp_nat_mul,mul_div_cancel₀ _ hm.ne']

theorem exp_negative (hu : 0 ≤ u) (hm : u < m) :
    (1-u/m)^m ≤ exp (-u) ∧ exp (-u) ≤ ((1+u/m)^m)⁻¹ := by
  have hp := hu.trans_lt hm
  constructor
  · have hh := sub_nonneg.mpr ((div_lt_one hp).mpr hm).le
    rw [sub_eq_add_neg,←neg_div] at hh ⊢
    exact corner_le hp hh
  rw [exp_neg]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (corner_le hp (by positivity))

theorem corner_limit (u : ℝ) :
    Tendsto (fun m : ℕ => ((1+u/m)^m)⁻¹-(1-u/m)^m) atTop (𝓝 0) := by
  simpa only [neg_div,exp_neg,sub_eq_add_neg,add_neg_cancel] using
    ((Real.tendsto_one_add_div_pow_exp u).inv₀ (exp_pos u).ne').sub
      (Real.tendsto_one_add_div_pow_exp (-u))

def ratioBound (u : ℝ) (n : ℕ) := (u^n / n.factorial)*(1-u/(n+1))⁻¹

theorem ratio_limit (u : ℝ) : Tendsto (ratioBound u) atTop (𝓝 0) := by
  have hu := (NormedSpace.expSeries_div_hasSum_exp ℝ u).summable.tendsto_atTop_zero
  have hn : Tendsto (fun n : ℕ => u/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      exact le_add_of_nonneg_right zero_le_one)
  simpa using hu.mul ((hn.const_sub (1:ℝ)).inv₀ (by simp))

theorem ratio_tail (hu : 0 ≤ u) (hn : u < (n:ℝ)+1) : tail u n ≤ ratioBound u n := by
  let r := u/(n+1)
  have hr : r < 1 := (div_lt_one (by positivity)).mpr hn
  have hp : 0 ≤ r := by unfold r; positivity
  have hs := (hasSum_geometric_of_lt_one hp hr).mul_left (u^n/n.factorial)
  refine hasSum_le ?_ ((hasSum_nat_add_iff' n).mpr (poisson_sum u)) hs
  intro i
  induction i with
  | zero =>
    simp only [zero_add,pow_zero,mul_one,poisson]
    exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))
  | succ i ih =>
    rw [pow_succ,←mul_assoc,Nat.succ_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hp)
    rw [show poisson u (i+n+1) = poisson u (i+n) * (u/((i+n:ℕ)+1)) by
      rw [poisson,poisson,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hu (by positivity)
      (by push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) i)])) (poisson_nn hu _)

end RenewableSelfRevision.Predictor

