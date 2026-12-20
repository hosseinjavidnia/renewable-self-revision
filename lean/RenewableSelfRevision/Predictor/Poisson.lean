import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Module

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

structure Killed (Q : Matrix S S ℝ) : Prop where
  off : ∀ i j, i ≠ j → 0 ≤ Q i j
  rows : ∀ i, ∑ j, Q i j ≤ 0

structure Subkernel (P : Matrix S S ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j ≤ 1

theorem Subkernel.id : Subkernel (1 : Matrix S S ℝ) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split <;> simp
  intro i
  simp [Matrix.one_apply]

theorem Subkernel.mul (h : Subkernel P) (h' : Subkernel R) : Subkernel (P*R) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.nn _ _) (h'.nn _ _)
  intro i
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (h.rows i)
  intro k _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (h.nn _ _) (h'.rows k)

theorem Subkernel.pow (h : Subkernel P) (n : ℕ) : Subkernel (P^n) := by
  induction n with
  | zero => rw [pow_zero];exact Subkernel.id
  | succ n ih => rw [pow_succ];exact ih.mul h

theorem Subkernel.norm (h : Subkernel P) : ‖P‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(_ : ℝ≥0)) : ℝ) ≤ ((↑(1 : ℝ≥0)) : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le ?_
  intro i _
  rw [←NNReal.coe_le_coe,NNReal.coe_sum,NNReal.coe_one]
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (h.nn _ _)] using h.rows i

def Step (Q : Matrix S S ℝ) (a : ℝ) := 1 + a⁻¹ • Q

theorem Killed.uniform (h : Killed Q) (ha : 0 < a) (hb : ∀ i, -Q i i ≤ a) :
    Subkernel (Step Q a) := by
  constructor
  · intro i j
    rw [Step,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl,←div_eq_inv_mul]
      linarith [(le_div_iff₀ ha).mpr (show (-1:ℝ)*a ≤ Q i i by linarith [hb i])]
    rw [if_neg he,zero_add]
    exact mul_nonneg (inv_pos.mpr ha).le (h.off _ _ he)
  intro i
  simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ha).le (h.rows i))).trans
      (Subkernel.id.rows i)

def flow (Q : Matrix S S ℝ) (t : ℝ) := NormedSpace.exp ℝ (t • Q)

theorem flow_zero : flow Q 0 = 1 := by simp [flow]

theorem flow_add (Q : Matrix S S ℝ) (a b : ℝ) :
    flow Q (a+b) = flow Q a * flow Q b := by
  rw [flow,add_smul]
  exact Matrix.exp_add_of_commute _ _ _ (((Commute.refl Q).smul_left a).smul_right b)

theorem poisson_identity (Q : Matrix S S ℝ) (ha : 0 < a) (t : ℝ) :
    flow Q t = exp (-(a*t)) • NormedSpace.exp ℝ ((a*t) • Step Q a) := by
  have he : t • Q = (-(a*t)) • (1 : Matrix S S ℝ) + (a*t) • Step Q a := by
    rw [Step,smul_add,smul_smul,mul_comm a t,mul_inv_cancel_right₀ ha.ne',neg_smul,
      neg_add_cancel_left]
  rw [flow,he,←Algebra.algebraMap_eq_smul_one,
    Matrix.exp_add_of_commute ℝ (algebraMap ℝ (Matrix S S ℝ) (-(a*t))) ((a*t) • Step Q a)
      (by exact Algebra.commutes _ _),
    ←NormedSpace.algebraMap_exp_comm,←Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

def poisson (a : ℝ) (n : ℕ) := exp (-a) * (a^n / n.factorial)

theorem poisson_nn (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poisson a n := by
  unfold poisson
  positivity

theorem poisson_sum (a : ℝ) : HasSum (poisson a) 1 := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℝ a).mul_left (exp (-a))
  rw [←Real.exp_eq_exp_ℝ,←exp_add,neg_add_cancel,exp_zero] at hs
  exact hs

theorem poisson_mean (a : ℝ) : HasSum (fun n => poisson a n * n) a := by
  rw [←hasSum_nat_add_iff' 1,sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  have hs := (poisson_sum a).mul_left a
  rw [mul_one] at hs
  refine hs.congr_fun (fun n => ?_)
  rw [poisson,poisson,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hn : (0:ℝ) < n+1 := by positivity
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp

theorem uniformization (Q : Matrix S S ℝ) (ha : 0 < a) (t : ℝ) :
    HasSum (fun n => poisson (a*t) n • Step Q a ^ n) (flow Q t) := by
  rw [poisson_identity Q ha]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ((a*t) • Step Q a)).const_smul
    (exp (-(a*t)))).congr_fun fun n => ?_
  rw [smul_pow,smul_smul,smul_smul,poisson,div_eq_inv_mul,mul_assoc (exp _)]



theorem row_norm (P : Matrix S S ℝ) (i : S) :
    ∑ j, |P i j| ≤ ‖P‖ := by
  rw [Matrix.linfty_opNorm_def]
  have he := Finset.le_sup (f:=fun i => ∑ j, ‖P i j‖₊) (mem_univ i)
  simpa only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs] using NNReal.coe_le_coe.mpr he

theorem diagonal_le (Q : Matrix S S ℝ) (i : S) : -Q i i ≤ ‖Q‖ :=
  (neg_le_abs _).trans ((single_le_sum (f:=fun j => |Q i j|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans (row_norm Q i))

theorem Killed.subkernel (h : Killed Q) (ht : 0 ≤ t) : Subkernel (flow Q t) := by
  let c := ‖Q‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hp := h.uniform hc (fun i => (diagonal_le Q i).trans (lt_add_one _).le)
  have he := uniformization Q hc t
  have hn : ∀ i j, 0 ≤ flow Q t i j := by
    intro i j
    have hh : Continuous (fun A : Matrix S S ℝ => A i j) := by fun_prop
    refine ge_of_tendsto ((hh.tendsto _).comp he.tendsto_sum_nat) ?_
    filter_upwards with n
    rw [Function.comp_apply,Matrix.sum_apply]
    exact sum_nonneg fun k _ => mul_nonneg (poisson_nn (mul_nonneg hc.le ht) k)
      ((hp.pow k).nn i j)
  have hb : ‖flow Q t‖ ≤ 1 := by
    refine he.norm_le_of_bounded (poisson_sum (c*t)) ?_
    intro n
    have h' := poisson_nn (mul_nonneg hc.le ht) n
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h']
    exact mul_le_of_le_one_right h' (hp.pow n).norm
  exact ⟨hn,fun i => (sum_le_sum fun _ _ => le_abs_self _).trans
    ((row_norm _ i).trans hb)⟩

def truncated (Q : Matrix S S ℝ) (a t : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, poisson (a*t) n • Step Q a ^ n

def tail (u : ℝ) (N : ℕ) := 1 - ∑ n ∈ Finset.range N, poisson u n

theorem tail_limit (u : ℝ) : Tendsto (tail u) atTop (𝓝 0) := by
  simpa only [sub_self] using (poisson_sum u).tendsto_sum_nat.const_sub 1

theorem truncation (h : Killed Q) (ha : 0 < a) (hb : ∀ i, -Q i i ≤ a)
    (ht : 0 ≤ t) (N : ℕ) :
    ‖flow Q t - truncated Q a t N‖ ≤ tail (a*t) N := by
  have hu := (hasSum_nat_add_iff' N).mpr (uniformization Q ha t)
  have hv := (hasSum_nat_add_iff' N).mpr (poisson_sum (a*t))
  refine hu.norm_le_of_bounded hv ?_
  intro n
  have h' := poisson_nn (mul_nonneg ha.le ht) (n+N)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h']
  exact mul_le_of_le_one_right h' ((h.uniform ha hb).pow _).norm


end RenewableSelfRevision.Predictor

