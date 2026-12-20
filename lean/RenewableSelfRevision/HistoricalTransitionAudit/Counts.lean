import RenewableSelfRevision.HistoricalDynamics.Token
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace RenewableSelfRevision.HistoricalTransitionAudit.Counts
open Finset HistoricalDynamics.Token

def price (p : ℕ) (c z : Fin 3) : ℕ :=
  if c=z then 0 else if c.val+2=z.val ∨ z.val+2=c.val then p else 2

def next (p μ h e : ℕ) (c z : Fin 3) :=
  min 12 (e-price p c z + h*(2-μ))

def step (p μ h e : ℕ) (c : Fin 3) (f : ℕ → Fin 3 → ℕ) (z : Fin 3) :=
  if μ+price p c z < e then f (next p μ h e c z) z else 0

def ways (p μ h : ℕ) : ℕ → ℕ → Fin 3 → ℕ
  | 0,_,_ => 1
  | n+1,e,c =>
    let g := step p μ h e c (ways p μ h n)
    g 0+g 1+g 2

def accepts (p μ h : ℕ) : ∀ {n : ℕ},(Fin n → Fin 3) → ℕ → Fin 3 → ℕ
  | 0,_,_,_ => 1
  | _+1,w,e,c => step p μ h e c (accepts p μ h (Fin.tail w)) (w 0)

theorem one {n : ℕ} (p μ h : ℕ) (w : Fin n → Fin 3) (e : ℕ) (c : Fin 3) :
    accepts p μ h w e c ∈ ({0,1} : Finset ℕ) := by
  induction n generalizing e c with
  | zero => simp [accepts]
  | succ n ih =>
    rw [accepts,step]
    split
    · exact ih _ _ _
    simp

theorem words (p μ h n e : ℕ) (c : Fin 3) :
    ways p μ h n e c = ∑ w : Fin n → Fin 3,accepts p μ h w e c := by
  induction n generalizing e c with
  | zero => simp [accepts,ways]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3))
      (fun w => accepts p μ h w e c),Fintype.sum_prod_type,Fin.sum_univ_three]
    simp [Fin.consEquiv,accepts,ways,step,ih]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem totals :
    ways 7 1 6 8 12 0=6501 ∧ ways 7 1 7 8 12 0=6561 ∧
    ways 6 1 4 8 12 0=6340 ∧ ways 6 1 6 8 12 0=6561 ∧
    ways 6 0 4 8 12 0=6561 ∧ ways 6 0 6 8 12 0=6561 ∧
    ways 6 2 4 8 12 0=493 ∧ ways 6 2 6 8 12 0=493 := by
  decide +kernel

end RenewableSelfRevision.HistoricalTransitionAudit.Counts
