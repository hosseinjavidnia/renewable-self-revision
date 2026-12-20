import RenewableSelfRevision.Stroke.Price
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Reverse the order of the principal block, so that the special
diagonal entry is last. Two successive Laplace expansions. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable (L c d : ℝ) (n : ℕ)

def block (L c d : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i = j then (if i.val+1 = n then L-c else L)
    else if i.val+1 = j.val ∨ j.val+1 = i.val then -d else 0)

def minor (n : ℕ) := (block L c d n).det

theorem skip : (block L c d (n+1)).submatrix Fin.succ Fin.succ = block L c d n := by
  ext i j
  simp [block]

theorem minor_zero : minor L c d 0 = 1 := by simp [minor]
theorem minor_one : minor L c d 1 = L-c := by simp [minor,block]

theorem cofactor :
    ((block L c d (n+2)).submatrix Fin.succ (Fin.succAbove 1)).det =
      -d * minor L c d n := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have h : ((block L c d (n+2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      (Fin.succAbove 0) Fin.succ = block L c d n := by
    ext i j
    simp [block]
  rw [h]
  have h0 : ((block L c d (n+2)).submatrix Fin.succ (Fin.succAbove 1)) 0 0 = -d := by
    simp [block]
  have h1 (j : Fin n) : ((block L c d (n+2)).submatrix Fin.succ (Fin.succAbove 1)) j.succ 0 = 0 := by
    simp [block]
  simp only [h0,h1,mul_zero,zero_mul,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,minor]

theorem recurrence : minor L c d (n+2) =
    L * minor L c d (n+1) - d^2 * minor L c d n := by
  rw [minor,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h1 : block L c d (n+2) 0 (Fin.succ 0) = -d := by simp [block]
  have h0 : block L c d (n+2) 0 0 = L := by simp [block]
  have h2 (j : Fin n) : block L c d (n+2) 0 j.succ.succ = 0 := by simp [block,(Fin.succ_ne_zero _).symm]
  rw [h1]
  simp only [h0,h2,mul_zero,zero_mul,sum_const_zero,add_zero,Fin.succAbove_zero,
    Fin.val_succ,Fin.val_zero,Fin.succ_zero_eq_one,skip,cofactor,minor,pow_zero,Fin.val_one,pow_one]
  ring

end RenewableSelfRevision.Stroke
