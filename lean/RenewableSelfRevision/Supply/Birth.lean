import RenewableSelfRevision.Supply.Stock

/-! Interior birth, hold and death weights. Birth at a full store clips.
A charged opportunity at empty stock instead becomes a passive period. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical

def birth (b u q : ℝ) := (1-u)*b*q
def rest (b u q v : ℝ) := (1-u)*b*(1-q) + u*v*q
def debit (u q v : ℝ) := u*v*(1-q)
def bid (b u q v x : ℝ) := rest b u q v + birth b u q*x + debit u q v/x
def receipt (q : ℝ) (M i : ℕ) (f : ℕ → ℝ) := (1-q)*f i + q*f (min M (i+1))
def action (b u q v : ℝ) (M i : ℕ) (f : ℕ → ℝ) :=
  if i = 0 then b * receipt q M i f
  else (1-u)*b * receipt q M i f + u*v * receipt q M (i-1) f

theorem action_eq (b u q v : ℝ) (M : ℕ) (i : Bin M) (f : ℕ → ℝ) :
    (stock b u q v M *ᵥ fun j => f j.val) i = action b u q v M i.val f := by
  rw [stock_mul,Fintype.sum_prod_type]
  have hi : min M i.val = i.val := min_eq_right (by omega)
  by_cases h : i.val = 0
  · simp [turn,flag,coin,take,offer,h,deliver,after,refill,action,receipt]
    ring
  have hh : min i.val 1 = 1 := min_eq_right (by omega)
  simp [turn,flag,coin,take,offer,h,hi,hh,deliver,after,refill,action,receipt]
  ring

variable {b u q v x : ℝ} {M i : ℕ}

theorem action_pos (b u q v : ℝ) (hi : 0 < i) (hM : i ≤ M) (f : ℕ → ℝ) :
    action b u q v M i f =
      rest b u q v * f i + birth b u q * f (min M (i+1)) + debit u q v * f (i-1) := by
  rw [action,if_neg hi.ne',receipt,receipt,Nat.sub_add_cancel hi,min_eq_right hM]
  unfold rest birth debit
  ring

theorem bid_eq (b u q v : ℝ) (hx : x ≠ 0) :
    bid b u q v x = (1-q+q*x)*((1-u)*b+u*v/x) := by
  unfold bid birth rest debit
  field_simp
  ring

theorem bid_gap (b u q v : ℝ) (hx : x ≠ 0) :
    ideal b u v - bid b u q v x = ((debit u q v - birth b u q*x)*(x-1))/x := by
  unfold bid birth rest debit ideal
  field_simp
  ring

theorem geometric (b u q v : ℝ) (hx : 0 < x) (hi : 0 < i) :
    rest b u q v * x^i + birth b u q * x^(i+1) + debit u q v * x^(i-1) =
      bid b u q v x * x^i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.succ_sub_one,pow_succ x (k+1),pow_succ,bid]
  field_simp

end RenewableSelfRevision.Supply
