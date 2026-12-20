import RenewableSelfRevision.SupplyAudit.Slot
import RenewableSelfRevision.Supply.Disabled

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

def live : Lane S := {D with d:=0}

omit [Fintype S] in
theorem live_fill (F : Value S) (h : ℕ) :
    D.live.fill F h = D.fill F h := rfl

theorem exhausted (hM : D.M = 0) (n : ℕ) (i : S) :
    D.greedy n 0 i = D.b^n ∧ D.optimal n 0 i = D.b^n := by
  induction n with
  | zero => simp [greedy,optimal]
  | succ n ih =>
    rw [greedy,optimal,pow_succ']
    simp only [offerValue,if_true,max_self,bypass,fill,hM,Nat.zero_min,ih.1,ih.2]
    constructor <;> ring

theorem powered [DecidableEq S] (n : ℕ) (h : Bin D.M) (i : S) :
    D.live.greedy n h.val i = ((Inlet.kernel D.K D.b D.u D.q D.M ^ n) *ᵥ 1) (h,i) := by
  induction n generalizing h i with
  | zero => simp [greedy]
  | succ n ih =>
    rw [greedy,pow_succ',←mulVec_mulVec,Inlet.apply,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,←ih,offerValue,bypass,live_fill,flag,coin,
      Bool.false_eq_true,if_false,if_true]
    by_cases hz : h.val = 0
    · simp [hz,deliver,take,after,refill,fill,live]
      ring
    rw [if_neg hz,draw,live_fill]
    have hpos : 1 ≤ h.val := Nat.one_le_iff_ne_zero.mpr hz
    have hh := Nat.le_of_lt_succ h.isLt
    rw [show D.live.K = D.K from rfl, distribute]
    simp [deliver,take,offer,after,refill,fill,min_eq_right hpos,min_eq_right hh,
      Nat.sub_add_cancel hpos,live]
    ring

theorem bare (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i) (n h : ℕ) (hm : h ≤ D.M) (i : S) :
    D.bypass (D.live.greedy n) h i ≤ D.live.offerValue n (D.live.greedy n) h i := by
  have hc := D.live.constant_case (L:=D.b) hL le_rfl le_rfl (fun _ => rfl) n h hm i
  exact sub_nonneg.mp hc

theorem bareOptimal (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i) (hu : 0 < D.u) (n h : ℕ) (hm : h ≤ D.M) :
    D.live.greedy n h = D.live.optimal n h :=
  (D.live.criterion hu).mpr (D.live.constant_case (L:=D.b) hL le_rfl le_rfl (fun _ => rfl))
    n h hm

end RenewableSelfRevision.Supply.Lane
