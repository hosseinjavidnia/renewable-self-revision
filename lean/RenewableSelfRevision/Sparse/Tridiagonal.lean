import RenewableSelfRevision.Sparse.Positive
import RenewableSelfRevision.Robin.Continuous

/-! The symmetric tridiagonal kernel. The sole diagonal term is at
zero, and the step beyond the far wall is killed. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ}

abbrev Site (B : ℕ) := Fin (B+1)
def matrix (B : ℕ) (z : ℝ) : Matrix (Site B) (Site B) ℝ :=
  Matrix.of fun i j =>
    ((if i.val+1 = j.val then 1 else 0) +
      (if j.val+1 = i.val then 1 else 0) +
      (if i.val=0 ∧ j.val=0 then exp (-z/B) else 0)) / 2

def rho (B : ℕ) (z : ℝ) := radius (matrix B z)
def objective (B : ℕ) (z : ℝ) := (B:ℝ)^2 * (2*log (rho B z) + log (cosh (z/B)))
def domain (B : ℕ) := Ioo 0 (π / ((B:ℝ)+2))
def ratio (B : ℕ) (k : ℝ) := sin (((B:ℝ)+2)*k) / sin (((B:ℝ)+1)*k)
def weight (B : ℕ) (k : ℝ) := -(B:ℝ)*log (ratio B k)
def mode (B : ℕ) (k : ℝ) (i : Site B) := sin (((B:ℝ)+1-i.val)*k)

theorem nn (B : ℕ) (z : ℝ) : NN (matrix B z) := by
  intro i j
  rw [matrix,Matrix.of_apply]
  split_ifs <;> positivity

theorem forward (z : ℝ) (i j : Site B) (h : i.val+1 = j.val) : edge (matrix B z) i j := by
  rw [edge,matrix,Matrix.of_apply,if_pos h]
  split_ifs <;> positivity

theorem backward (z : ℝ) (i j : Site B) (h : j.val+1 = i.val) : edge (matrix B z) i j := by
  rw [edge,matrix,Matrix.of_apply,if_pos h]
  split_ifs <;> positivity

theorem connected (z : ℝ) (i j : Site B) : reach (matrix B z) i j := by
  have hh (n : ℕ) (hn : n < B+1) : ⟨n,hn⟩ ∈ component (matrix B z) 0 := by
    induction n with
    | zero => exact self_mem _ _
    | succ n ih =>
      have h := ih (by omega)
      exact ⟨h.1.tail (forward z _ _ rfl),.head (backward z _ _ rfl) h.2⟩
  exact component_reach (hh _ i.isLt) (hh _ j.isLt)

theorem positive (B : ℕ) (z : ℝ) : 0 < rho B z := by
  apply irreducible_positive (nn _ _) (connected _)
  exact ⟨0,0,by simp [edge,matrix]; positivity⟩

theorem row (B : ℕ) (z : ℝ) (x : Site B → ℝ) (i : Site B) :
    (matrix B z *ᵥ x) i =
      ((if hi : i.val < B then x ⟨i.val+1,by omega⟩ else 0) +
       (if hi : 0 < i.val then x ⟨i.val-1,by omega⟩ else exp (-z/B)*x 0)) / 2 := by
  simp only [mulVec,dotProduct,matrix,Matrix.of_apply,div_mul_eq_mul_div,add_mul,←sum_div,
    sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [add_assoc]
  congr 2
  · by_cases hi : i.val < B
    · rw [dif_pos hi,sum_eq_single (⟨i.val+1,by omega⟩ : Site B)]
      · exact if_pos rfl
      · intro j _ hj
        exact if_neg (by intro h; exact hj (Fin.ext h.symm))
      simp
    rw [dif_neg hi]
    exact sum_eq_zero fun j _ => if_neg (by omega)
  by_cases hi : 0 < i.val
  · rw [dif_pos hi,sum_eq_single (⟨i.val-1,by omega⟩ : Site B)]
    · simp [Nat.sub_add_cancel hi,hi.ne']
    · intro j _ hj
      exact if_neg (by intro h; exact hj (Fin.ext (by dsimp only; omega)))
    simp
  rw [dif_neg hi,show i.val = 0 by omega]
  simp [Fin.val_eq_zero_iff,Finset.sum_ite_eq']

end RenewableSelfRevision.Sparse.Residual
