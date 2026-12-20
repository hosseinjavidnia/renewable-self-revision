import RenewableSelfRevision.Ensemble.Changes

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

def gate : Matrix Bool Bool ℝ := of fun i j =>
  if i then (if j then 0.80 else 0) else (if j then 0.01 else 0.90)

def accessKernel := (0.50*0.40:ℝ) • (1 : Matrix Bool Bool ℝ) + (0.50:ℝ) • gate

theorem delayed :
    accessKernel false false = 0.65 ∧ accessKernel false true = 0.005 ∧
    accessKernel true false = 0 ∧ accessKernel true true = 0.60 ∧
    (∀ n : ℕ, (accessKernel^n) true true = (0.60:ℝ)^n) ∧
    (∀ n : ℕ, (0.65:ℝ)^n*0.005 ≤ (accessKernel^(n+1)) false true) ∧
    Tendsto (fun n : ℕ => (accessKernel^(n+1)) false true /
      (accessKernel^(n+1)) true true) atTop atTop := by
  have he : accessKernel false false = 0.65 ∧ accessKernel false true = 0.005 ∧
      accessKernel true false = 0 ∧ accessKernel true true = 0.60 := by
    norm_num [accessKernel,gate]
  obtain ⟨ha,hb,hc,hd⟩ := he
  have h (n : ℕ) : (accessKernel^n) false false = (0.65:ℝ)^n ∧
      (accessKernel^n) true true = (0.60:ℝ)^n ∧ (accessKernel^n) true false = 0 ∧
      0 ≤ (accessKernel^n) false true := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp only [Matrix.mul_apply,Fintype.sum_bool,ha,hb,hc,hd,ih.1,ih.2.1,ih.2.2.1,pow_succ]
      have hp := ih.2.2.2
      refine ⟨by ring,by ring,by ring,by positivity⟩
  have hh (n : ℕ) : (0.65:ℝ)^n*0.005 ≤ (accessKernel^(n+1)) false true := by
    rw [pow_succ,Matrix.mul_apply,Fintype.sum_bool,hb,hd,(h n).1]
    exact le_add_of_nonneg_left (mul_nonneg (h n).2.2.2 (by norm_num))
  refine ⟨ha,hb,hc,hd,fun n => (h n).2.1,hh,?_⟩
  refine tendsto_atTop_mono ?_ ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 0.65/0.60 by norm_num)).atTop_mul_const (show (0:ℝ) < 0.005/0.60 by norm_num))
  intro n
  rw [(h (n+1)).2.1,div_pow,div_mul_div_comm,pow_succ]
  exact div_le_div_of_nonneg_right (hh _) (by positivity)

end RenewableSelfRevision.Ensemble
