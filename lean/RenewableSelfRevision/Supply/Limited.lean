import RenewableSelfRevision.Supply.Taper

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {b u q v x r : ℝ} {M : ℕ}

def ramp (x : ℝ) (N i : ℕ) := x^i * ((N:ℝ)+1-i)

theorem ramp_eq {i N : ℕ} (hi : 0 < i) (hx : 0 < x) :
    rest b u q v * ramp x N i + birth b u q * ramp x N (i+1) +
      debit u q v * ramp x N (i-1) =
      bid b u q v x * ramp x N i + (debit u q v - birth b u q*x^2)*x^(i-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.succ_sub_one]
  unfold ramp bid
  push_cast
  rw [pow_succ x (k+1),pow_succ]
  field_simp
  ring

theorem boundary_bid (hb : 0 < b) (hv : 0 < v) (u q : ℝ) :
    bid b u q v (v/b) = (1-q)*b + q*v := by
  rw [bid_eq _ _ _ _ (div_pos hv hb).ne']
  field_simp
  ring

theorem low_bid (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hd : birth b u q * (v/b)^2 ≤ debit u q v) (M : ℕ) :
    bid b u q v (v/b) - q*v/((M:ℝ)+1) ≤ rho (stock b u q v M) := by
  let x := v/b
  have hx : 0 < x := div_pos hv hb
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  apply sub (stock_nn hb hu hq hv M) (w:=fun i => ramp x M i.val)
    ⟨0,by simp [ramp]; positivity⟩
  intro i
  rw [action_eq,Pi.smul_apply,smul_eq_mul]
  have hi : i.val ≤ M := by omega
  have hr : 0 < ramp x M i.val := by
    have hh : (i.val:ℝ) ≤ M := by exact_mod_cast hi
    exact mul_pos (pow_pos hx _) (by linarith)
  have hm : ramp x M (i.val+1) ≤ ramp x M (min M (i.val+1)) := by
    rcases hi.eq_or_lt with he|hl
    · simpa [he,ramp] using (pow_pos hx M).le
    rw [min_eq_right (by omega)]
  rcases (Nat.zero_le i.val).eq_or_lt with hz|hh
  · rw [←hz,action,if_pos rfl,receipt]
    rw [←hz] at hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hm hq.1.le) _) hb.le)
    rw [boundary_bid hb hv]
    simp [ramp,x]
    field_simp
    linarith
  rw [action_pos _ _ _ _ hh hi]
  refine le_trans ?_ (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hm ha.le) _) _)
  rw [ramp_eq hh hx]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _
    (div_nonneg (mul_pos hq.1 hv).le (by positivity))) hr.le).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hd) (pow_pos hx _).le))

end RenewableSelfRevision.Supply
