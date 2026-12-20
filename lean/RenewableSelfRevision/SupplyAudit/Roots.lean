import RenewableSelfRevision.SupplyAudit.Product
import RenewableSelfRevision.Supply.StockGap

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

theorem kernel_nn (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (M : ℕ) : NN (kernel K b u q M) := by
  intro i j
  rw [kernel,of_apply]
  refine sum_nonneg fun a _ => ?_
  split
  · exact mul_nonneg (flag_nn hu.1.le hu.2.le hq.1.le hq.2.le _)
      (mul_nonneg (pow_nonneg hb.le _) (pow_nn nn _ _ _))
  exact le_rfl

theorem tensor [Nonempty S] (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (ir : ∀ i j, reach K i j) (hs : 0 < rho K) (M : ℕ) :
    rho (kernel K b u q M) = rho (stock b u q (rho K) M) := by
  obtain ⟨x,_,hx,_,he,_⟩ := Supply.irreducible nn ir
  obtain ⟨f,_,hf,_,hr,_⟩ := Supply.irreducible (stock_nn hb hu hq hs M) (stock_reach hb hu hq hs)
  apply eigen (a:=fun p => f p.1*x p.2) (kernel_nn nn hb hu hq M)
    (fun p => mul_pos (hf _) (hx _)) (peak_nn _ _)
  ext ⟨h,i⟩
  have hrf : (stock b u q (rho K) M *ᵥ f) h = peak (stock b u q (rho K) M) 1 * f h :=
    congrFun hr h
  simp only [apply,Pi.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←hrf,stock_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change flag u q a * (_ * (K ^ take h.val a *ᵥ (f (deliver M h a) • x)) i) = _
  rw [mulVec_smul,eigen_power he]
  simp only [Pi.smul_apply,smul_eq_mul,turn]
  ring

theorem strict (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (hv : s < v) (hm : 0 < M) :
    rho (stock b u q s M) < rho (stock b u q v M) := by
  obtain ⟨f,_,hf,_,hr,_⟩ := Supply.irreducible (stock_nn hb hu hq (hs.trans hv) M)
    (stock_reach hb hu hq (hs.trans hv))
  have h (i : Bin M) (a : Flag) : turn b u q s i.val a * f (deliver M i a) ≤
      turn b u q v i.val a * f (deliver M i a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hv.le _) (pow_nonneg hb.le _))
      (flag_nn hu.1.le hu.2.le hq.1.le hq.2.le _)) (hf _).le
  apply strict_super (stock_nn hb hu hq hs M) (stock_reach hb hu hq hs) hf
  · intro i
    rw [←smul_eq_mul,←Pi.smul_apply,←hr,stock_mul,stock_mul]
    exact sum_le_sum fun a _ => h i a
  let i : Bin M := ⟨1,by omega⟩
  refine ⟨i,?_⟩
  rw [←smul_eq_mul,←Pi.smul_apply,←hr,stock_mul,stock_mul]
  refine sum_lt_sum (fun a _ => h i a) ⟨(true,true),mem_univ _,mul_lt_mul_of_pos_right ?_ (hf _)⟩
  simpa [i,turn,flag,coin,take,offer] using mul_lt_mul_of_pos_left hv (mul_pos hu.1 hq.1)

end RenewableSelfRevision.Supply.Inlet
