import RenewableSelfRevision.Supply.Suppression
import RenewableSelfRevision.Transport.Stocks

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Filter Topology
open scoped Classical

/- Vertices are phase/port pairs. A terminated thread enters a
zero-use cemetery. Birth labels refer to the first post-load vertex. -/
structure Rotation (S : Type) where
  next : S → S
  charges : S → List ℝ
  birth : S → Option ℝ

namespace Rotation
variable {S : Type} (R : Rotation S)

def debit (i : S) := (R.charges i).sum

def net : S → ℕ → ℝ
  | _,0 => 0
  | i,n+1 => R.debit i + net (R.next i) n

theorem net_add (i : S) (n k : ℕ) :
    R.net i (n+k) = R.net i n + R.net (R.next^[n] i) k := by
  induction n generalizing i with
  | zero => simp [net]
  | succ n ih =>
    rw [Nat.succ_add,net,net,ih,Function.iterate_succ_apply,add_assoc]

theorem net_period (i : S) {k : ℕ} (h : R.next^[k] i = i) (n : ℕ) :
    R.net i (n*k) = n*R.net i k := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm,net_add,h,ih]
    push_cast
    ring

abbrev stage (i : S) := Fin ((R.charges i).length+1)
def partialUse (i : S) (n : ℕ) := ((R.charges i).take n).sum
def guard (i : S) := univ.sup' (univ_nonempty : (univ : Finset (R.stage i)).Nonempty)
    (fun n => R.partialUse i n.val)
def sizes (i : S) := univ.sup' (univ_nonempty : (univ : Finset (R.stage i)).Nonempty)
    (fun n => |R.partialUse i n.val|)

theorem bounded (i : S) (n : ℕ) :
    R.partialUse i n ≤ R.guard i ∧ |R.partialUse i n| ≤ R.sizes i := by
  let k : R.stage i := ⟨min n (R.charges i).length, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hh : R.partialUse i n = R.partialUse i k.val := by
    rcases le_total n (R.charges i).length with h|h
    · simp [k,min_eq_left h]
    simp [partialUse,k,min_eq_right h,List.take_of_length_le h]
  rw [hh]
  exact ⟨Finset.le_sup' (fun n : R.stage i => R.partialUse i n.val) (mem_univ k),
    Finset.le_sup' (fun n : R.stage i => |R.partialUse i n.val|) (mem_univ k)⟩

theorem guard_nn (i : S) : 0 ≤ R.guard i := by simpa [partialUse] using (R.bounded i 0).1
theorem sizes_nn (i : S) : 0 ≤ R.sizes i := (abs_nonneg _).trans (R.bounded i 0).2

def request (i : S) (n : ℕ) := R.net i n + R.guard (R.next^[n] i)

variable [Fintype S]
def reserve (i : S) := univ.sup' (univ_nonempty :
    (univ : Finset (Fin (Fintype.card S + 1))).Nonempty) (fun n => R.request i n.val)

def rotations := ∀ i k, 0 < k → k ≤ Fintype.card S → R.next^[k] i = i → R.net i k ≤ 0

def loads := ∀ i b, R.birth i = some b → R.reserve i ≤ b

theorem early (i : S) (n : ℕ) (hn : n ≤ Fintype.card S) :
    R.request i n ≤ R.reserve i :=
  Finset.le_sup' (fun k : Fin (Fintype.card S + 1) => R.request i k.val)
    (mem_univ ⟨n,Nat.lt_succ_of_le hn⟩)

theorem repeat_vertex (i : S) :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card S ∧ R.next^[a] i = R.next^[b] i := by
  obtain ⟨a,b,hn,hh⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card S + 1) => R.next^[k.val] i) (by simp)
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨a,b,h,Nat.le_of_lt_succ b.isLt,hh⟩
  exact ⟨b,a,h,Nat.le_of_lt_succ a.isLt,hh.symm⟩

theorem request_bound (h : R.rotations) (i : S) (n : ℕ) :
    R.request i n ≤ R.reserve i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ Fintype.card S
    · exact R.early i n hn
    obtain ⟨a,b,h1,h2,hh⟩ := R.repeat_vertex i
    have hu := h (R.next^[a] i) (b-a) (by omega) (by omega) (by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel h1.le,←hh])
    have hv := R.net_add i a (b-a)
    rw [show a+(b-a)=b by omega] at hv
    let k := n-b
    have hk : a+k < n := by unfold k; omega
    refine le_trans ?_ (ih _ hk)
    conv => lhs; rw [show n=b+k by unfold k; omega]
    rw [request,request,net_add,net_add,add_comm b k,add_comm a k,
      Function.iterate_add_apply,Function.iterate_add_apply,hv,←hh]
    linarith

theorem start (i : S) : R.guard i ≤ R.reserve i := by
  simpa [request,net] using R.early i 0 (Nat.zero_le _)

theorem pass (h : R.rotations) (i : S) :
    R.reserve (R.next i) ≤ R.reserve i - R.debit i := by
  refine Finset.sup'_le _ _ (fun n _ => ?_)
  have hh := R.request_bound h i (n.val+1)
  rw [request,net,Function.iterate_succ_apply] at hh
  unfold request
  linarith

end Rotation
end RenewableSelfRevision.Supply
