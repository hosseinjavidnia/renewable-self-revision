import RenewableSelfRevision.Supply.Clear

/-! Last-departure counts for labelled Euler tours. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Euler
open Finset Real Entry Entry.Graph Filter Topology
open scoped Classical
variable {S E : Type*} [Fintype E] {G : Graph S E} {D : Set E} {c : E → ℕ} {e : E}
  {i j r : S} {k : ℕ}

def amount (s : E → S) (c : E → ℕ) (i : S) :=
  ∑ e, if s e = i then c e else 0

def consume (c : E → ℕ) (e : E) (a : E) := c a - if a=e then 1 else 0

def balance (G : Graph S E) (r i : S) (c : E → ℕ) :=
  ∀ j, amount G.src c j + (if r=j then 1 else 0) =
    amount G.dst c j + (if i=j then 1 else 0)

def outgoing (G : Graph S E) (D : Set E) (i : S) := ∃ e ∈ D, G.src e = i

theorem member_le (s : E → S) (c : E → ℕ) (e : E) :
    c e ≤ amount s c (s e) := by
  refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun a => if s a = s e then c a else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ e))
  simp

theorem amount_pos (s : E → S) : 0 < amount s c i ↔ ∃ e, s e = i ∧ 0 < c e := by
  unfold amount
  rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ,true_and]
  exact exists_congr fun e => by split <;> simp_all

omit [Fintype E] in
theorem cut (hc : 0 < c e) (a : E) :
    consume c e a + (if a=e then 1 else 0) = c a := by
  unfold consume
  split
  next h => subst a; omega
  omega

theorem cut_total (hc : 0 < c e) :
    (∑ a, consume c e a) + 1 = ∑ a, c a := by
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    sum_congr (s₁:=univ) rfl (fun a _ => cut hc a)

theorem cut_amount (hc : 0 < c e) (s : E → S) (i : S) :
    amount s (consume c e) i + (if s e = i then 1 else 0) = amount s c i := by
  have he (a : E) : (if s a = i then consume c e a else 0) +
      (if a=e then (if s e=i then 1 else 0) else 0) =
      (if s a = i then c a else 0) := by
    by_cases h : a=e
    · subst a
      by_cases h' : s e = i <;> simp [h']
      simpa using cut hc e
    simp [consume,h]
  simpa [sum_add_distrib,amount] using sum_congr (s₁:=univ) rfl (fun a _ => he a)

theorem cut_balance (hc : 0 < c e) (h : balance G r (G.src e) c) :
    balance G r (G.dst e) (consume c e) := by
  intro j
  have he := h j
  rw [←cut_amount hc,←cut_amount hc] at he
  omega

theorem end_at_root (hc : (∑ a, c a)=0) (h : balance G r i c) : i = r := by
  have hz (a) : c a = 0 := Nat.eq_zero_of_le_zero ((single_le_sum (f:=c)
    (fun j _ => Nat.zero_le _) (mem_univ a)).trans_eq hc)
  by_contra hn
  have hh := h r
  simp [amount,hz,hn] at hh

omit [Fintype E] in
theorem consume_le (c : E → ℕ) (e a : E) : consume c e a ≤ c a := Nat.sub_le _ _

end RenewableSelfRevision.Supply.Euler
