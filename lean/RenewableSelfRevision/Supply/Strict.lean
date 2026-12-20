import RenewableSelfRevision.Supply.StockGap

/-! A one-pellet minimum after every round. The reserve index starts at
zero, so that the physical capacity is M+1. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {b u q v x : ℝ} {M : ℕ}

def hard (b u q v : ℝ) (M : ℕ) : Matrix (Bin M) (Bin M) ℝ :=
  of fun i j => stock b u q v (M+1) i.succ j.succ

theorem hard_mul (b u q v : ℝ) (M : ℕ) (i : Bin M) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (hard b u q v M *ᵥ fun j => f (j.val+1)) i = action b u q v (M+1) (i.val+1) f := by
  change _ = action b u q v (M+1) i.succ.val f
  rw [←action_eq,mulVec,dotProduct,mulVec,dotProduct]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp [hard,hf]

theorem hard_row (b u q v : ℝ) (M : ℕ) (i : Bin M) (f : ℕ → ℝ) :
    (hard b u q v M *ᵥ fun j => f j.val) i =
      rest b u q v * f i.val + birth b u q * f (min M (i.val+1)) +
      debit u q v * (if i.val = 0 then 0 else f (i.val-1)) := by
  let F : ℕ → ℝ := fun n => if n = 0 then 0 else f (n-1)
  have he (n : ℕ) : F (n+1) = f n := by simp [F]
  rw [show (fun j : Bin M => f j.val) = (fun j : Bin M => F (j.val+1)) by
    funext; rw [he],hard_mul _ _ _ _ M i F (by simp [F]),action_pos _ _ _ _ (by omega)
      (by omega),he,Nat.succ_sub_one,show min (M+1) (i.val+1+1) = min M (i.val+1)+1 by omega,he]

theorem hard_nn (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (M : ℕ) : NN (hard b u q v M) :=
  fun i j => stock_nn hb hu hq hv _ i.succ j.succ

theorem hard_reach (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (i j : Bin M) : reach (hard b u q v M) i j := by
  have step (i j : Bin M) (a : Flag) (h : after (M+1) (i.val+1) a = j.val+1) :
      0 < hard b u q v M i j := by
    rw [hard,of_apply,stock,of_apply]
    apply sum_pos'
    · intro f _
      split
      · exact (turn_pos hb hu hq hv _ _).le
      · exact le_rfl
    · exact ⟨a,mem_univ _,by rw [if_pos (Fin.ext h)]; exact turn_pos hb hu hq hv _ _⟩
  have h (n : ℕ) (hn : n ≤ M) :
      reach (hard b u q v M) 0 ⟨n,by omega⟩ ∧ reach (hard b u q v M) ⟨n,by omega⟩ 0 := by
    induction n with
    | zero => exact ⟨.refl,.refl⟩
    | succ n ih =>
      have h1 := step ⟨n,by omega⟩ ⟨n+1,by omega⟩ (false,true) (by
        simp [after,refill,take,offer]; omega)
      have h2 := step ⟨n+1,by omega⟩ ⟨n,by omega⟩ (true,false) (by
        simp [after,refill,take,offer]; omega)
      exact ⟨(ih (by omega)).1.tail h1,(ih (by omega)).2.head h2⟩
  exact (h i.val (by omega)).2.trans (h j.val (by omega)).1

theorem hard_test (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hx : 1 ≤ x) (M : ℕ) :
    rho (hard b u q v M) < bid b u q v x := by
  have hx0 := one_pos.trans_le hx
  have ha := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have hd : 0 < debit u q v := mul_pos (mul_pos hu.1 hv) (sub_pos.mpr hq.2)
  have hc : rest b u q v + birth b u q*x < bid b u q v x :=
    lt_add_of_pos_right _ (div_pos hd hx0)
  have h0 : (hard b u q v M *ᵥ fun j => x^j.val) 0 < bid b u q v x * x^(0 : Bin M).val := by
    rw [hard_row]
    simp
    exact (add_le_add_left (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hx (min_le_right M 1)).trans_eq (pow_one _)) ha.le) _).trans_lt hc
  apply strict_super (v:=fun i => x^i.val) (hard_nn hb hu hq hv M)
    (hard_reach hb hu hq hv) (fun _ => pow_pos hx0 _) _ ⟨0,h0⟩
  intro i
  rcases (Nat.zero_le i.val).eq_or_lt with hz|hh
  · have hi : i = 0 := Fin.ext hz.symm
    subst i
    exact h0.le
  rw [hard_row,if_neg hh.ne',←geometric _ _ _ _ hx0 hh]
  exact add_le_add_right (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (min_le_right _ _)) ha.le) _) _

end RenewableSelfRevision.Supply
