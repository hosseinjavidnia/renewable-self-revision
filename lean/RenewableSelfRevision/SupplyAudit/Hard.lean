import RenewableSelfRevision.Supply.Hardware
import RenewableSelfRevision.SupplyAudit.Product
import RenewableSelfRevision.Supply.StockGap

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

def restricted (K : Matrix S S ℝ) (b u q : ℝ) (M : ℕ) :
    Matrix (Bin M × S) (Bin M × S) ℝ :=
  of fun x y => kernel K b u q (M+1) (x.1.succ,x.2) (y.1.succ,y.2)

theorem split (K : Matrix S S ℝ) (b u q : ℝ) (M : ℕ) (h : Bin M) (i : S)
    (F : Bin M × S → ℝ) :
    (restricted K b u q M *ᵥ F) (h,i) = ∑ g : Bin M, ∑ a,
      if deliver (M+1) h.succ a=g.succ then
        turn b u q 1 (h.val+1) a *
          (K^(take (h.val+1) a) *ᵥ fun j => F (g,j)) i else 0 := by
  simp only [restricted,kernel,of_apply,mulVec,dotProduct,sum_mul]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases hh : deliver (M+1) h.succ a = g.succ
  · simp [turn,hh,mul_sum,mul_assoc]
  simp [hh]

theorem restricted_mass (K : Matrix S S ℝ) (ν : S → ℝ) (b u q : ℝ) (M n : ℕ) (h : Bin M) :
    ν ⬝ᵥ (fun i => (restricted K b u q M ^ n *ᵥ 1) (h,i)) =
      strictPay b u q M n h (survival K ν) := by
  induction n generalizing h ν with
  | zero => simp [strictPay,survival]; rfl
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,strictPay,dotProduct]
    simp only [split,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    split
    next _ =>
      have heq : (fun k => survival K ν (take (h.val+1) a+k)) =
          survival K (ν ᵥ* K^take (h.val+1) a) := by
        ext k
        rw [survival,survival,pow_add,←mulVec_mulVec,dotProduct_mulVec]
      rw [heq,←ih,←dotProduct_mulVec,dotProduct,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm ..
    next _ => simp

theorem restricted_rate (nn : NN K) (hν : 0 ≤ ν) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hr : 0 < peak K ν) (h : Bin M) :
    Perron.Block.factor (fun n => ν ⬝ᵥ (fun i => (restricted K b u q M ^ n *ᵥ 1) (h,i))) =
      rho (hard b u q (peak K ν) M) := by
  simp only [restricted_mass]
  exact strict_rate hb hu hq hr (powered_order nn hν hr) _ _

theorem single (K : Matrix S S ℝ) (b u q : ℝ) (i j : S) :
    restricted K b u q 0 (0,i) (0,j) =
    (((1-u)*b) • (1 : Matrix S S ℝ) + (u*q) • K) i j := by
  simp [restricted,kernel,Fintype.sum_prod_type,deliver,after,refill,take,offer,
    flag,coin,Matrix.one_apply]
  split <;> ring

end RenewableSelfRevision.Supply.Inlet
