import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact inversion of the old joined packet accounts. No stochastic assumptions. -/
namespace RenewableSelfRevision.Operations

/-- A bill with subunit residual and a whole count uniquely identifies both. -/
theorem unpack {N a b c d : ℕ} (u : b < N) (v : d < N)
    (h : N * a + b = N * c + d) : a = c ∧ b = d := by
  have one : ∀ i j x y : ℕ, y < N → N * i + x = N * j + y → i ≤ j := by
    intro i j x y hy ht
    by_contra hg
    have hh := Nat.mul_le_mul_left N (show j+1 ≤ i by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have ha := Nat.le_antisymm (one a c b d v h) (one c a d b u h.symm)
  exact ⟨ha, Nat.add_left_cancel (by simpa [ha] using h : N * c+b = N*c+d)⟩

/-- A whole-K external offset identifies the aggregate missing repair count,
including when either report has changed other sub-K debits. -/
theorem repair_delta {K D E E' D' I m s t r r' k : ℕ}
    (ga : s < K) (gb : t < K)
    (a : D = K*(36*m+r)+s) (b : D' = K*(36*m+r')+t)
    (a' : D + E = I) (b' : D' + E' = I)
    (h : D = D' + K*k) :
    r = r' + k ∧ s = t ∧ E' = E + K*k := by
  have u : K*(36*m+r)+s = K*(36*m+r'+k)+t := by
    rw [←a,h,b,Nat.mul_add K (36*m+r')]; omega
  obtain ⟨ha,hb⟩ := unpack ga gb u
  omega

/-- The import count uses a distinct radix and a different subunit bill. -/
theorem import_equality {K n n' m s t : ℕ} (ga : s < K) (gb : t < K)
    (h : K*(1000*n+36*m)+s = K*(1000*n'+36*m)+t) :
    n = n' ∧ s = t := by
  obtain ⟨ha,hb⟩ := unpack ga gb h
  omega

/-- The frame residual separates the three missing counters. -/
def frame (p f c : ℕ) : ℕ :=
  10^200*p + ((2*10^29-1)*f + 96*c)

theorem frame_injective {p f c p' f' c' : ℕ}
    (x : f ≤ 222*58) (y : f' ≤ 222*58)
    (z : c ≤ f) (w : c' ≤ f') (h : frame p f c = frame p' f' c') :
    p = p' ∧ f = f' ∧ c = c' := by
  unfold frame at h
  have bound : ∀ i j : ℕ, i ≤ 222*58 → j ≤ i →
      (2*10^29-1)*i + 96*j < 10^200 ∧ 96*j < 2*10^29-1 := by
    intro i j hi hj
    have hu := Nat.mul_le_mul_left (2*10^29-1) hi
    have hv := Nat.mul_le_mul_left 96 (le_trans hj hi)
    exact ⟨lt_of_le_of_lt (Nat.add_le_add hu hv) (by decide),lt_of_le_of_lt hv (by decide)⟩
  have t := bound f c x z
  have v := bound f' c' y w
  obtain ⟨ha,hb⟩ := unpack t.1 v.1 h
  obtain ⟨hc,hd⟩ := unpack t.2 v.2 hb
  exact ⟨ha,hc,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 96) hd⟩

/-- Newly admitted short-window copies, including those on P. -/
theorem short_injective {j j' l l' : ℕ} (hj : j ≤ 222*58*10^166)
    (hk : j' ≤ 222*58*10^166)
    (h : 10^69*j + 10^240*l = 10^69*j' + 10^240*l') :
    j = j' ∧ l = l' := by
  have ha : 10^69*j < 10^240 := by omega
  have hb : 10^69*j' < 10^240 := by omega
  obtain ⟨hu,hv⟩ := unpack ha hb (by omega : 10^240*l + 10^69*j = 10^240*l' + 10^69*j')
  omega

/-- Matching aggregate accounts cannot locate a repair between two distinct stages.
Both amended counts remain nonnegative and respect the same original upper caps. -/
theorem allocation_ambiguity {u v a b k : ℕ} (pos : 0 < k)
    (ha : k ≤ a) (hb : k ≤ b) (ua : a ≤ u) (vb : b ≤ v) :
    ∃ r s r' s' : ℕ, r ≤ u ∧ r' ≤ u ∧ s ≤ v ∧ s' ≤ v ∧
      r + s + k = a + b ∧ r' + s' = r + s ∧ r ≠ r' ∧ s ≠ s' :=
  ⟨a-k,b,a,b-k,by omega⟩

end RenewableSelfRevision.Operations

