import RenewableSelfRevision.Supply.Critical
import RenewableSelfRevision.Supply.Disabled
import RenewableSelfRevision.Supply.MarkedSlot

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology Set
open scoped Classical
variable {b u q v l d : ℝ} {M : ℕ}

theorem stock_nn_closed (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (M : ℕ) : NN (stock b u q v M) := by
  intro i j
  rw [stock,of_apply]
  apply sum_nonneg
  intro a _
  split
  · exact mul_nonneg (flag_nn hu.1 hu.2 hq.1 hq.2 _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg hv _))
  exact le_rfl

theorem zero_or_all (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hv : 0 < v) (hM : 0 < M) (h : q=0 ∨ u=1) :
    rho (stock b u q v M) = (1-q)*b+q*v := by
  let x := v/b
  have hx := div_pos hv hb
  have hnn := stock_nn_closed hb.le hu hq hv.le M
  refine eigen (a:=fun i => x^i.val) hnn (fun _ => pow_pos hx _)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hb.le) (mul_nonneg hq.1 hv.le)) ?_
  ext i
  rw [action_eq _ _ _ _ _ _ (fun j => x^j),Pi.smul_apply,smul_eq_mul]
  rcases Nat.eq_zero_or_pos i.val with hz|hh
  · simp [action,hz,receipt,min_eq_right (show 1 ≤ M from hM),x]
    field_simp
  rw [action_pos _ _ _ _ hh (by have := i.isLt; omega)]
  have he : x^i.val = x^(i.val-1)*x := by rw [←pow_succ,Nat.sub_add_cancel hh]
  rw [he]
  rcases h with rfl|rfl <;> unfold rest birth debit <;> unfold x <;> field_simp <;> ring

theorem no_calls (hb : 0 < b) (hq : q ∈ Icc (0:ℝ) 1) (hv : 0 < v) (M : ℕ) :
    rho (stock b 0 q v M) = b := by
  have hnn := stock_nn_closed hb.le ⟨le_rfl,one_pos.le⟩ hq hv.le M
  refine eigen (a:=1) hnn (fun _ => one_pos) hb.le ?_
  ext i
  rw [stock_rows]
  simp [ideal]

theorem no_stores (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hv : 0 < v) : rho (stock b u q v 0) = b := by
  refine eigen (a:=1) (stock_nn_closed hb.le hu hq hv.le 0) (fun _ => one_pos) hb.le ?_
  ext i
  rw [stock_rows]
  simp

theorem all_produce (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (hv : b < v) (hM : 0 < M) :
    rho (stock b u 1 v M) = ideal b u v := by
  let f (i : ℕ) := if i=0 then b else ideal b u v
  have hp : 0 < ideal b u v := by unfold ideal; nlinarith [hu.1]
  refine eigen (a:=fun i => f i.val)
    (stock_nn_closed hb.le hu ⟨one_pos.le,le_rfl⟩ (hb.trans hv).le M)
    (fun i => by dsimp [f]; split; exact hb; exact hp) hp.le ?_
  ext i
  rw [action_eq _ _ _ _ _ _ f,Pi.smul_apply,smul_eq_mul]
  have hi := i.isLt
  have hn : min M (i.val+1) ≠ 0 := by omega
  by_cases hz : i.val=0
  · simp [action,hz,receipt,min_eq_right (show 1 ≤ M from hM),f,mul_comm]
  simp only [action,if_neg hz,receipt,f,if_neg hn,if_neg (show min M (i.val-1+1) ≠ 0 by omega)]
  unfold ideal
  ring

theorem protective_shift (M h : ℕ) (f : Flag) :
    min (M+1) ((h+1)-take h f+f.2.toNat) = after M h f + 1 := by
  have ht : take h f ≤ h := min_le_left ..
  unfold after refill
  omega

end RenewableSelfRevision.Supply
