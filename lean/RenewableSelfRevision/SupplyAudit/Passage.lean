import RenewableSelfRevision.SupplyAudit.Roots

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

variable (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
include nn hb hu hq

theorem step (h : Bin M) (i j : S) (a : Flag) :
    flag u q a * (b^(1-take h.val a) * (K^(take h.val a)) i j) ≤
      kernel K b u q M (h,i) (deliver M h a,j) := by
  rw [kernel,of_apply]
  refine le_trans ?_ (single_le_sum (f:=fun f => if deliver M h f = deliver M h a then
    flag u q f * (b^(1-take h.val f) * (K^(take h.val f)) i j) else 0) ?_ (mem_univ a))
  · simp
  intro f _
  dsimp only
  split
  · exact mul_nonneg (flag_nn hu.1.le hu.2.le hq.1.le hq.2.le _)
      (mul_nonneg (pow_nonneg hb.le _) (pow_nn nn _ _ _))
  exact le_rfl

theorem blind (h : Bin M) (i : S) (a : Bool) :
    ((1-u)*coin q a)*b ≤ kernel K b u q M (h,i)
      (⟨min M (h.val+a.toNat),Nat.lt_succ_of_le (min_le_left _ _)⟩,i) := by
  simpa [deliver,after,refill,flag,take,offer,coin] using step nn hb hu hq h i i (false,a)

theorem power (h : Bin M) (hp : 0 < h.val) {i j : S} (e : edge K i j) (a : Bool) :
    edge (kernel K b u q M) (h,i)
      (⟨min M (h.val-1+a.toNat),Nat.lt_succ_of_le (min_le_left _ _)⟩,j) := by
  have hc : 0 < coin q a := by cases a <;> simp [coin,hq.1,hq.2]
  have z := step nn hb hu hq h i j (true,a)
  have he : take h.val (true,a) = 1 := min_eq_right hp
  simp only [flag,show coin u true = u from rfl,he,tsub_self,pow_zero,one_mul,pow_one,
    deliver,after,refill] at z
  exact (mul_pos (mul_pos hu.1 hc) e).trans_le z

theorem charge (h : Bin M) (i : S) (n : ℕ) :
    ((1-u)*q*b)^n ≤ (kernel K b u q M ^ n) (h,i)
      (⟨min M (h.val+n),Nat.lt_succ_of_le (min_le_left _ _)⟩,i) := by
  have km := kernel_nn nn hb hu hq M
  induction n generalizing h with
  | zero =>
    simp [min_eq_right (Nat.le_of_lt_succ h.isLt)]
  | succ n ih =>
    let k : Bin M := ⟨min M (h.val+1),Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hh : (1-u)*q*b ≤ kernel K b u q M (h,i) (k,i) := blind nn hb hu hq h i true
    have hl := ih k
    have ht : min M (k.val+n) = min M (h.val+n.succ) := by simp only [k]; omega
    simp only [ht] at hl
    rw [pow_succ',pow_succ',Matrix.mul_apply]
    have hn := mul_pos (mul_pos (sub_pos.mpr hu.2) hq.1) hb
    exact (mul_le_mul hh hl (pow_nonneg hn.le n) (km _ _)).trans
      (single_le_sum (fun j _ => mul_nonneg (km _ j) (pow_nn km n j _)) (mem_univ (k,i)))

theorem full (h : Bin M) (i : S) :
    ((1-u)*q*b)^M ≤ (kernel K b u q M ^ M) (h,i) (Fin.last M,i) := by
  simpa [min_eq_left (Nat.le_add_left M h.val),Fin.last] using charge nn hb hu hq h i M

end RenewableSelfRevision.Supply.Inlet
