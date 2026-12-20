import RenewableSelfRevision.Supply.Strict

/-! A quadratic and two linear test profiles give all three limiting prices.
No regularity of the limiting eigenvectors is assumed. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {b u q v x r : ℝ} {M : ℕ}

theorem taper (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : 0 < f 1)
    (h : ∀ i, 0 < i → i ≤ M+1 → r*f i ≤ action b u q v (M+1) i f) :
    r ≤ rho (hard b u q v M) ∧ r ≤ rho (stock b u q v (M+1)) := by
  constructor
  · apply sub (hard_nn hb hu hq hv M) (w:=fun i => f (i.val+1)) ⟨0,h1⟩
    intro i
    rw [hard_mul _ _ _ _ _ _ f h0]
    exact h _ (by omega) (by omega)
  · apply sub (stock_nn hb hu hq hv (M+1)) (w:=fun i => f i.val) ⟨⟨1,by omega⟩,h1⟩
    intro i
    rw [action_eq]
    rcases (Nat.zero_le i.val).eq_or_lt with hz|hh
    · simp [←hz,h0,action,receipt]
      exact (mul_pos hb (mul_pos hq.1 h1)).le
    exact h _ hh (by omega)

theorem high_bid (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hd : debit u q v ≤ birth b u q) (M : ℕ) :
    bid b u q v 1 - debit u q v/((M:ℝ)+1) ≤ rho (hard b u q v M) ∧
    bid b u q v 1 - debit u q v/((M:ℝ)+1) ≤ rho (stock b u q v (M+1)) := by
  apply taper hb hu hq hv (f:=fun i => (i:ℝ)) (by simp) (by simp)
  intro i hi hM
  have hn : 0 < debit u q v := mul_pos (mul_pos hu.1 hv) (sub_pos.mpr hq.2)
  rw [action_pos _ _ _ _ hi hM,bid,Nat.cast_sub hi,Nat.cast_one,div_one,mul_one]
  rcases hM.eq_or_lt with he|hl
  · subst i
    rw [min_eq_left (by omega)]
    push_cast
    field_simp
    linarith
  rw [min_eq_right (by omega)]
  push_cast
  have hh : 0 ≤ debit u q v/((M:ℝ)+1) * i := by positivity
  linarith

def bar (x : ℝ) (N i : ℕ) := x^i * i * ((N:ℝ)+1-i)

theorem bar_eq {i N : ℕ} (hi : 0 < i) (hx : 0 < x)
    (hd : debit u q v = birth b u q*x^2) :
    rest b u q v * bar x N i + birth b u q * bar x N (i+1) +
      debit u q v * bar x N (i-1) =
      bid b u q v x * bar x N i - 2*birth b u q*x*x^i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.succ_sub_one]
  unfold bar bid
  push_cast
  rw [hd,pow_succ x (k+1),pow_succ]
  field_simp
  ring

theorem middle_bid (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hx : 0 < x) (hd : debit u q v = birth b u q*x^2) (M : ℕ) :
    bid b u q v x - 2*birth b u q*x/((M:ℝ)+1) ≤ rho (hard b u q v M) ∧
    bid b u q v x - 2*birth b u q*x/((M:ℝ)+1) ≤ rho (stock b u q v (M+1)) := by
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  apply taper hb hu hq hv (f:=bar x (M+1)) (by simp [bar]) (by simp [bar]; positivity)
  intro i hi hM
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hM
  have hm : bar x (M+1) (i+1) ≤ bar x (M+1) (min (M+1) (i+1)) := by
    rcases hM.eq_or_lt with he|hl
    · subst i
      rw [min_eq_left (by omega)]
      simp [bar]
      positivity
    rw [min_eq_right (by omega)]
  rw [action_pos _ _ _ _ hi hM]
  refine le_trans ?_ (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hm ha.le) _) _)
  rw [bar_eq hi hx hd,sub_mul,sub_le_sub_iff_left]
  have h3 : (M:ℝ)+1 ≤ (i:ℝ) * ((M:ℝ)+1+1-i) := by nlinarith
  unfold bar
  push_cast
  field_simp
  nlinarith

end RenewableSelfRevision.Supply
