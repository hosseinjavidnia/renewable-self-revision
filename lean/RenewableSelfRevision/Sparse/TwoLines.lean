import RenewableSelfRevision.Sparse.Minimize

/-! Payment labels change the tilted weight, including when a charge
is spilled at the origin. Independent sign noise is averaged exactly. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ}

def factor (B : ℕ) (z : ℝ) (i : Site B) := exp (i.val * z / B)

def charged (B : ℕ) (z : ℝ) : Matrix (Site B) (Site B) ℝ :=
  Matrix.of fun i j =>
    ((if i.val+1 = j.val then exp (z/B) else 0) +
      (if j.val+1 = i.val then exp (-z/B) else 0) +
      (if i.val=0 ∧ j.val=0 then exp (-z/B) else 0)) / 2

def joint (B : ℕ) (z : ℝ) : Matrix (Site B × Site B) (Site B × Site B) ℝ :=
  Matrix.of fun x y => ((exp (z/B)+exp (-z/B))/2) *
    (charged B z x.1 y.1 * charged B z x.2 y.2)

theorem charged_eq (z : ℝ) (i j : Site B) :
    charged B z i j = matrix B z i j * factor B z j / factor B z i := by
  rw [charged,matrix,Matrix.of_apply,Matrix.of_apply,factor,factor,mul_div_assoc,←exp_sub]
  by_cases h : i.val+1 = j.val
  · have hh : ¬ j.val+1 = i.val := by omega
    have hh' : ¬ (i.val = 0 ∧ j.val = 0) := by omega
    rw [if_pos h,if_pos h,if_neg hh,if_neg hh,if_neg hh',←h,Nat.cast_add,
      Nat.cast_one,show ((i.val:ℝ)+1)*z/B-i.val*z/B = z/B by ring]
    ring
  by_cases h' : j.val+1 = i.val
  · have hh' : ¬ (i.val = 0 ∧ j.val = 0) := by omega
    rw [if_neg h,if_neg h,if_pos h',if_pos h',if_neg hh',←h',Nat.cast_add,
      Nat.cast_one,show (j.val:ℝ)*z/B-(j.val+1)*z/B = -z/B by ring]
    ring
  rw [if_neg h,if_neg h,if_neg h',if_neg h']
  split <;> simp_all

theorem charged_nn (B : ℕ) (z : ℝ) : NN (charged B z) := by
  intro i j
  rw [charged_eq]
  exact div_nonneg (mul_nonneg (nn _ _ _ _) (exp_pos _).le) (exp_pos _).le

theorem joint_nn (B : ℕ) (z : ℝ) : NN (joint B z) := by
  intro i j
  rw [joint,Matrix.of_apply]
  exact mul_nonneg (by positivity) (mul_nonneg (charged_nn _ _ _ _) (charged_nn _ _ _ _))

theorem charged_vector (B : ℕ) (z : ℝ) :
    ∃ x : Site B → ℝ, (∀ i, 0 < x i) ∧ charged B z *ᵥ x = rho B z • x := by
  obtain ⟨v,_,hv,_,he,_⟩ := irreducible_vectors (nn B z) (connected z)
  refine ⟨fun i => v i / factor B z i,fun _ => div_pos (hv _) (exp_pos _),?_⟩
  funext i
  trans (matrix B z *ᵥ v) i / factor B z i
  · rw [mulVec,mulVec,dotProduct,dotProduct,sum_div]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [charged_eq]
    have hh : 0 < factor B z j := exp_pos _
    field_simp
  rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]
  rfl

theorem joint_vector (B : ℕ) (z : ℝ) :
    ∃ x : Site B × Site B → ℝ, (∀ i, 0 < x i) ∧
      joint B z *ᵥ x = (rho B z ^ 2 * cosh (z/B)) • x := by
  obtain ⟨v,hv,he⟩ := charged_vector B z
  refine ⟨fun i => v i.1 * v i.2,fun _ => mul_pos (hv _) (hv _),?_⟩
  funext i
  trans cosh (z/B) * ((charged B z *ᵥ v) i.1 * (charged B z *ᵥ v) i.2)
  · rw [mulVec,dotProduct,Fintype.sum_prod_type,cosh_eq,←neg_div,mulVec,mulVec,
      dotProduct,dotProduct,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [joint,Matrix.of_apply]
    ring
  rw [he]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem joint_radius (B : ℕ) (z : ℝ) : radius (joint B z) = rho B z ^ 2 * cosh (z/B) := by
  obtain ⟨v,hv,he⟩ := joint_vector B z
  exact positive_radius (joint_nn B z) (mul_nonneg (sq_nonneg _) (cosh_pos _).le) hv he

theorem joint_objective (B : ℕ) (z : ℝ) :
    (B:ℝ)^2 * log (radius (joint B z)) = objective B z := by
  rw [joint_radius,log_mul (pow_pos (positive _ _) _).ne' (cosh_pos _).ne',log_pow,objective]
  norm_num

end RenewableSelfRevision.Sparse.Residual
