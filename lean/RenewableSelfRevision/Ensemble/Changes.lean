import RenewableSelfRevision.Ensemble.Mixed

open Real Set Matrix Finset
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble

def linked (r ε : ℝ) : Matrix Bool Bool ℝ :=
  of fun i j => if i = j then r else if i then 0 else ε

theorem linked_power (r ε : ℝ) (n : ℕ) :
    (linked r ε)^n = linked (r^n) (n*ε*r^(n-1)) := by
  induction n with
  | zero =>
    ext i j
    cases i <;> cases j <;> simp [linked]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    cases i <;> cases j <;> simp [linked,Matrix.mul_apply,pow_succ]
    cases n
    · simp
    rw [Nat.add_sub_cancel,pow_succ]
    push_cast
    ring

/-- Only deployments refill. A full pocket after a live service
remains full, while an empty pocket cannot reach one. -/
def gated (b u v : ℝ) : Matrix Bool Bool ℝ :=
  diagonal (fun i => if i then (1-u)*b+u*v else b)

theorem gated_power (b u v : ℝ) (n : ℕ) :
    ((gated b u v)^n *ᵥ 1) false = b^n ∧
    ((gated b u v)^n *ᵥ 1) true = ((1-u)*b+u*v)^n := by
  simp [gated,Matrix.diagonal_pow,Matrix.mulVec,dotProduct]

theorem improvement {p r t : ℝ} (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * exp (-(r*t)) < p :=
  mul_lt_of_lt_one_right hp (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr ht)))

namespace Reuse
/-- m records an appropriate actual physical change. A marked pellet
is produced only at a change with a successful fresh capture. A fresh
arrival cannot overwrite a held pellet. -/
abbrev Tick := Dry × Bool
def new (r : Tick) := r.1.live && r.1.refill && r.2
def keep (m : Bool) (r : Tick) := (m && !r.1.held) || new r

def consumed : Bool → List Tick → ℕ
  | _,[] => 0
  | m,r::w => (draw m r.1.held).toNat + consumed (keep m r) w

def stored : Bool → List Tick → Bool
  | m,[] => m
  | m,r::w => stored (keep m r) w

def produced (w : List Tick) := (w.filter new).length

variable {V : Type*} (C : Collar V) (S : Finset V)

theorem balance (b m : Bool) (w : List Tick) (h : physical C S b (w.map Prod.fst)) :
    consumed m w + (stored m w).toNat = m.toNat + produced w := by
  induction w generalizing b m with
  | nil => simp [consumed,stored,produced]
  | cons r w ih =>
    rw [List.map_cons,physical] at h
    rw [consumed,stored,add_assoc,ih _ _ h.2.2.2]
    have he : new r → r.1.held := fun hn =>
      (Bool.and_eq_true_iff.mp (show b && r.1.held from
        (h.2.1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hn).1).1).1)).2
    simp only [produced,List.filter_cons,keep]
    cases m <;> cases hh : r.1.held <;> cases hn : new r <;>
      simp [hh,hn,draw] at he ⊢ <;> omega

theorem actual (b : Bool) (w : List Tick) (h : physical C S b (w.map Prod.fst)) :
    produced w ≤ consumed false w + 1 := by
  have he := balance C S b false w h
  cases hs : stored false w <;> simp [hs] at he <;> omega
end Reuse
end RenewableSelfRevision.Ensemble
